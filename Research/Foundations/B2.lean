import Init.Omega

namespace Research.B2

abbrev Table (n : Nat) := (Fin n → Bool) → Bool
abbrev Gate := Bool → Bool → Bool

inductive Wire (n : Nat) where
  | input : Fin n → Wire n
  | const : Bool → Wire n

def Wire.eval {n : Nat} (ρ : Fin n → Bool) : Wire n → Bool
  | .input i => ρ i
  | .const b => b

def Wire.rename {n m : Nat} (σ : Fin n → Wire m) : Wire n → Wire m
  | .input i => σ i
  | .const b => .const b

theorem Wire.eval_rename {n m : Nat} (w : Wire n) (σ : Fin n → Wire m)
    (ρ : Fin m → Bool) :
    (w.rename σ).eval ρ = w.eval (fun i => (σ i).eval ρ) := by
  cases w <;> rfl

def Wire.lift {n : Nat} : Wire n → Wire (n + 1)
  | .input i => .input i.succ
  | .const b => .const b

theorem Wire.eval_lift {n : Nat} (w : Wire n) (b : Bool) (ρ : Fin n → Bool) :
    w.lift.eval (Fin.cases b ρ) = w.eval ρ := by
  cases w <;> rfl

/-- Each gate extends the current environment at index zero. Its operands can
    reference only existing wires. Constants and the final output are free. -/
inductive Circuit : Nat → Type where
  | output {n : Nat} : Wire n → Circuit n
  | gate {n : Nat} : Gate → Wire n → Wire n → Circuit (n + 1) → Circuit n

def Circuit.eval {n : Nat} (c : Circuit n) (ρ : Fin n → Bool) : Bool :=
  match c with
  | .output w => w.eval ρ
  | .gate g a b tail => tail.eval (Fin.cases (g (a.eval ρ) (b.eval ρ)) ρ)

def Circuit.cost {n : Nat} : Circuit n → Nat
  | .output _ => 0
  | .gate _ _ _ tail => tail.cost + 1

def liftSubst {n m : Nat} (σ : Fin n → Wire m) : Fin (n + 1) → Wire (m + 1) :=
  Fin.cases (.input 0) (fun i => (σ i).lift)

theorem eval_liftSubst {n m : Nat} (σ : Fin n → Wire m)
    (b : Bool) (ρ : Fin m → Bool) (i : Fin (n + 1)) :
    (liftSubst σ i).eval (Fin.cases b ρ) =
      Fin.cases b (fun j => (σ j).eval ρ) i := by
  refine Fin.cases rfl (fun j => ?_) i
  exact Wire.eval_lift (σ j) b ρ

/-- Simultaneous wire substitution with constant folding. It preserves well-scoped
    witnesses by construction, even when several old inputs share a new wire. -/
def Circuit.specialize {n m : Nat} (c : Circuit n) (σ : Fin n → Wire m) : Circuit m :=
  match c with
  | .output w => .output (w.rename σ)
  | .gate g a b tail =>
      match a.rename σ, b.rename σ with
      | .const x, .const y => tail.specialize (Fin.cases (.const (g x y)) σ)
      | x, y => .gate g x y (tail.specialize (liftSubst σ))

theorem Circuit.eval_specialize {n m : Nat} (c : Circuit n) (σ : Fin n → Wire m)
    (ρ : Fin m → Bool) :
    (c.specialize σ).eval ρ = c.eval (fun i => (σ i).eval ρ) := by
  induction c generalizing m with
  | output w => exact Wire.eval_rename w σ ρ
  | @gate n g a b tail ih =>
      have ha := Wire.eval_rename a σ ρ
      have hb := Wire.eval_rename b σ ρ
      cases h₁ : a.rename σ <;> cases h₂ : b.rename σ <;>
        simp only [specialize, h₁, h₂, eval] <;> rw [ih, ← ha, ← hb, h₁, h₂]
      all_goals
        congr 1
        funext i
        first
        | exact eval_liftSubst σ _ ρ i
        | refine Fin.cases rfl (fun j => rfl) i

theorem Circuit.cost_specialize {n m : Nat} (c : Circuit n) (σ : Fin n → Wire m) :
    (c.specialize σ).cost ≤ c.cost := by
  induction c generalizing m with
  | output w => exact Nat.le_refl 0
  | gate g a b tail ih =>
      cases h₁ : a.rename σ <;> cases h₂ : b.rename σ <;>
        simp only [specialize, h₁, h₂, cost]
      all_goals first | exact Nat.succ_le_succ (ih _) | exact Nat.le_succ_of_le (ih _)

def Witness {n : Nat} (c : Circuit n) (f : Table n) (cap : Nat) : Prop :=
  c.eval = f ∧ c.cost ≤ cap

def MCSP {n : Nat} (f : Table n) (cap : Nat) : Prop :=
  ∃ c, Witness c f cap

def Essential {n : Nat} (f : Table n) (i : Fin n) : Prop :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

def GapMCSP {n : Nat} (f : Table n) (low high : Nat) : Prop × Prop :=
  (MCSP f low, ¬ MCSP f high)

theorem Witness.restrict {n m cap : Nat} {c : Circuit n} {f : Table n}
    (h : Witness c f cap) (σ : Fin n → Wire m) :
    Witness (c.specialize σ) (fun ρ => f (fun i => (σ i).eval ρ)) cap := by
  constructor
  · funext ρ
    rw [Circuit.eval_specialize, h.1]
  · exact Nat.le_trans (Circuit.cost_specialize c σ) h.2

theorem MCSP.restrict {n m cap : Nat} {f : Table n}
    (h : MCSP f cap) (σ : Fin n → Wire m) :
    MCSP (fun ρ => f (fun i => (σ i).eval ρ)) cap := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c.specialize σ, hc.restrict σ⟩

/-- Attach a fresh literal by a final XOR gate. The specializer at the neutral
    setting recovers the original truth table at cost no larger than the padded one. -/
def Circuit.xorOutput {n : Nat} (c : Circuit n) (w : Wire n) : Circuit n :=
  match c with
  | .output u => .gate Bool.xor u w (.output (.input 0))
  | .gate g a b tail => .gate g a b (tail.xorOutput w.lift)

theorem Circuit.eval_xorOutput {n : Nat} (c : Circuit n) (w : Wire n) (ρ : Fin n → Bool) :
    (c.xorOutput w).eval ρ = Bool.xor (c.eval ρ) (w.eval ρ) := by
  induction c with
  | output u => rfl
  | gate g a b tail ih =>
      simp only [xorOutput, eval, ih, Wire.eval_lift]

theorem Circuit.cost_xorOutput {n : Nat} (c : Circuit n) (w : Wire n) :
    (c.xorOutput w).cost = c.cost + 1 := by
  induction c with
  | output u => rfl
  | gate g a b tail ih => simp only [xorOutput, cost, ih]

/-- If the head gate is semantically an existing wire, bypassing it and
    specializing the tail removes at least one charged gate. -/
theorem Circuit.bypass_head {n : Nat} (g : Gate) (a b w : Wire n)
    (tail : Circuit (n + 1))
    (h : ∀ ρ, w.eval ρ = g (a.eval ρ) (b.eval ρ)) :
    ∃ c : Circuit n, c.eval = (Circuit.gate g a b tail).eval ∧
      c.cost + 1 ≤ (Circuit.gate g a b tail).cost := by
  let σ : Fin (n + 1) → Wire n := Fin.cases w (fun i => .input i)
  refine ⟨tail.specialize σ, ?_, ?_⟩
  · funext ρ
    rw [Circuit.eval_specialize]
    change tail.eval (fun i => (σ i).eval ρ) =
      tail.eval (Fin.cases (g (a.eval ρ) (b.eval ρ)) ρ)
    have he : (fun i => (σ i).eval ρ) =
        Fin.cases (g (a.eval ρ) (b.eval ρ)) ρ := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h ρ
      · rfl
    rw [he]
  · exact Nat.add_le_add_right (Circuit.cost_specialize tail σ) 1

end Research.B2

#print axioms Research.B2.Circuit.eval_specialize
#print axioms Research.B2.Circuit.cost_specialize
#print axioms Research.B2.Witness.restrict
#print axioms Research.B2.MCSP.restrict
#print axioms Research.B2.Circuit.eval_xorOutput
#print axioms Research.B2.Circuit.cost_xorOutput

#print axioms Research.B2.Circuit.bypass_head
