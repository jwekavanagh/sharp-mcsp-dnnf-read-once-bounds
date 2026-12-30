import Research.Foundations.B2
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

namespace Research.DiagramCount
open Research.B2 Finset

variable {n m s : ℕ}

/-- Syntactic equality identifies shared computations. Values need
not be distinct Boolean functions. -/
inductive Term (n : ℕ) where
  | leaf : Fin n ⊕ Bool → Term n
  | app : Gate → Term n → Term n → Term n

def Term.eval : Term n → Table n
  | .leaf (.inl i), x => x i
  | .leaf (.inr b), _ => b
  | .app g a b, x => g (a.eval x) (b.eval x)

def ready (S : Finset (Term n)) : Term n → Prop
  | .leaf _ => True
  | .app g a b => Term.app g a b ∈ S

def closed (S : Finset (Term n)) : Prop :=
  ∀ t ∈ S, ∃ g a b, t = .app g a b ∧ ready S a ∧ ready S b

theorem readyMono {S T : Finset (Term n)} (sub : S ⊆ T) {x : Term n}
    (ok : ready S x) : ready T x := by
  cases x with
  | leaf => trivial
  | app => exact sub ok

open scoped Classical in
theorem addGate (S : Finset (Term n)) (cl : closed S) (g : Gate) (a b : Term n)
    (ha : ready S a) (hb : ready S b) : closed (insert (.app g a b) S) := by
  intro t ht
  have sub : S ⊆ insert (.app g a b) S := subset_insert _ _
  rcases mem_insert.mp ht with rfl | h
  · exact ⟨g,a,b,rfl,readyMono sub ha,readyMono sub hb⟩
  obtain ⟨f,u,v,rfl,hu,hv⟩ := cl t h
  exact ⟨f,u,v,rfl,readyMono sub hu,readyMono sub hv⟩

def refTerm (env : Fin m → Term n) : Wire m → Term n
  | .input i => env i
  | .const b => .leaf (.inr b)

theorem refEval (env : Fin m → Term n) (w : Wire m) (x : Fin n → Bool) :
    (refTerm env w).eval x = w.eval (fun i => (env i).eval x) := by
  cases w <;> rfl

theorem collect (c : Circuit m) (env : Fin m → Term n) (S : Finset (Term n))
    (cl : closed S) (avail : ∀ i, ready S (env i)) :
    ∃ T : Finset (Term n), closed T ∧ T.card ≤ S.card + c.cost ∧
      ∃ t : Term n, ready T t ∧ ∀ x, t.eval x = c.eval (fun i => (env i).eval x) := by
  classical
  induction c generalizing S with
  | output w =>
    refine ⟨S,cl,le_rfl,refTerm env w,?_,refEval env w⟩
    cases w with
    | input i => exact avail i
    | const => trivial
  | @gate m g a b tail ih =>
    have ok (w : Wire m) : ready S (refTerm env w) := by
      cases w with
      | input i => exact avail i
      | const => trivial
    let t := Term.app g (refTerm env a) (refTerm env b)
    let T := insert t S
    have next (i : Fin (m+1)) : ready T (Fin.cases t env i) := by
      cases i using Fin.cases with
      | zero => exact (show t ∈ T from mem_insert_self _ _)
      | succ j => exact readyMono (subset_insert _ _) (avail j)
    obtain ⟨U,valid,bound,out,has,eq⟩ :=
      ih (Fin.cases t env) T (addGate S cl g _ _ (ok a) (ok b)) next
    refine ⟨U,valid,?_,out,has,fun x => ?_⟩
    · have ht : T.card ≤ S.card + 1 := card_insert_le _ _
      simp only [Circuit.cost]
      omega
    · rw [eq,Circuit.eval]
      congr 1
      funext i
      cases i using Fin.cases with
      | zero => simp [t,Term.eval,refEval]
      | succ j => rfl

def height : Term n → ℕ
  | .leaf _ => 0
  | .app _ a b => height a + height b + 1

theorem pad (S : Finset (Term n)) (cl : closed S) (k : ℕ) :
    ∃ T, closed T ∧ S ⊆ T ∧ T.card = S.card + k := by
  classical
  induction k generalizing S with
  | zero => exact ⟨S,cl,Subset.rfl,rfl⟩
  | succ k ih =>
    obtain ⟨t,ok,high⟩ : ∃ t, ready S t ∧ ∀ u ∈ S, height u ≤ height t := by
      by_cases h : S.Nonempty
      · obtain ⟨t,ht,htop⟩ := exists_max_image S height h
        refine ⟨t,?_,htop⟩
        cases t with
        | app => exact ht
        | leaf => trivial
      · exact ⟨.leaf (.inr false),trivial,fun u hu => (h ⟨u,hu⟩).elim⟩
    let g := Term.app Bool.and t t
    have fresh : g ∉ S := by
      intro h
      have bad := high g h
      simp only [g,height] at bad
      omega
    obtain ⟨T,valid,sub,eq⟩ := ih (insert g S) (addGate S cl _ _ _ ok ok)
    rw [card_insert_of_notMem fresh] at eq
    exact ⟨T,valid,Subset.trans (subset_insert _ _) sub,by omega⟩

theorem exactDiagram (f : Table n) (yes : MCSP f s) :
    ∃ S : Finset (Term n), closed S ∧ S.card = s ∧ ∃ t, ready S t ∧ t.eval = f := by
  obtain ⟨c,rfl,hc⟩ := yes
  let env := fun i : Fin n => Term.leaf (Sum.inl i)
  obtain ⟨S,cl,le,t,ok,eq⟩ := collect c env ∅ (by simp [closed]) (fun _ => trivial)
  rw [card_empty,zero_add] at le
  obtain ⟨T,valid,sub,size⟩ := pad S cl (s-S.card)
  exact ⟨T,valid,by omega,t,readyMono sub ok,funext eq⟩


abbrev Pin (n s : ℕ) := (Fin n ⊕ Bool) ⊕ Fin s
abbrev Diagram (n s : ℕ) := Pin n s × (Fin s → Gate × Pin n s × Pin n s)

def deref (v : Fin s → Term n) : Pin n s → Term n
  | .inl x => .leaf x
  | .inr i => v i

def Realizes (d : Diagram n s) (v : Fin s → Term n) : Prop :=
  ∀ i, v i = .app (d.2 i).1 (deref v (d.2 i).2.1) (deref v (d.2 i).2.2)

/-- Numbering is arbitrary. One realization in finite terms rules out
cycles. Any other realization must agree, even on unused vertices. -/
theorem rigid {d : Diagram n s} {v w : Fin s → Term n}
    (hv : Realizes d v) (hw : Realizes d w) (p : Pin n s) : deref v p = deref w p := by
  suffices ∀ t : Term n, ∀ q : Pin n s, deref v q = t → deref w q = t from
    (this _ p rfl).symm
  intro t
  induction t with
  | leaf x =>
    intro q h
    cases q with
    | inl => exact h
    | inr i =>
      change v i = _ at h
      rw [hv i] at h
      contradiction
  | app g a b ia ib =>
    intro q h
    cases q with
    | inl => contradiction
    | inr i =>
      change v i = _ at h
      rw [hv i] at h
      obtain ⟨e,l,r⟩ := Term.app.inj h
      change w i = _
      rw [hw i,e,ia _ l,ib _ r]

theorem nameReady (S : Finset (Term n)) (e : Fin s ≃ ↥S) (u : Term n) (ok : ready S u) :
    ∃ p : Pin n s, deref (fun i => (e i).val) p = u := by
  cases u with
  | leaf l => exact ⟨.inl l,rfl⟩
  | app g a b =>
    let v : ↥S := ⟨.app g a b,ok⟩
    exact ⟨.inr (e.symm v),congrArg Subtype.val (e.apply_symm_apply v)⟩

theorem encode (S : Finset (Term n)) (cl : closed S) (t : Term n) (ok : ready S t)
    (e : Fin s ≃ ↥S) :
    ∃ d : Diagram n s, Realizes d (fun i => (e i).val) ∧
      deref (fun i => (e i).val) d.1 = t := by
  let v := fun i => (e i).val
  have build (i : Fin s) :
      ∃ a : Gate × Pin n s × Pin n s, v i = .app a.1 (deref v a.2.1) (deref v a.2.2) := by
    obtain ⟨g,l,r,h,hl,hr⟩ := cl _ (e i).property
    obtain ⟨x,hx⟩ := nameReady S e l hl
    obtain ⟨y,hy⟩ := nameReady S e r hr
    exact ⟨(g,x,y),by simpa only [v,hx,hy] using h⟩
  choose desc good using build
  obtain ⟨p,hp⟩ := nameReady S e t ok
  exact ⟨(p,desc),good,hp⟩

def Represents (d : Diagram n s) (f : Table n) : Prop :=
  ∃ v, Realizes d v ∧ (deref v d.1).eval = f

theorem labelings (f : Table n) (yes : MCSP f s) :
    ∃ codes : Equiv.Perm (Fin s) → Diagram n s, Function.Injective codes ∧
      ∀ π, Represents (codes π) f := by
  classical
  obtain ⟨S,cl,size,t,ok,rfl⟩ := exactDiagram f yes
  let e : Fin s ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  choose codes fits out using fun π : Equiv.Perm (Fin s) => encode S cl t ok (π.trans e)
  refine ⟨codes,?_,fun π => ⟨_,fits π,congrArg Term.eval (out π)⟩⟩
  intro π σ eq
  have h := fits π
  rw [eq] at h
  apply Equiv.ext
  intro i
  apply e.injective
  exact Subtype.ext (rigid h (fits σ) (.inr i))

theorem diagramCard (n s : ℕ) :
    Fintype.card (Diagram n s) = (n+s+2)*(16*(n+s+2)^2)^s := by
  classical
  simp [Diagram,Pin,Gate,Fintype.card_prod,Fintype.card_sum,
    pow_two,show n+2+s = n+s+2 by omega]

theorem count (A : Finset (Table n)) (cap : ∀ f ∈ A, MCSP f s) :
    A.card * Nat.factorial s ≤ (n+s+2)*(16*(n+s+2)^2)^s := by
  classical
  choose codes inj spec using fun f : ↥A => labelings f.val (cap f.val f.property)
  let pack := fun p : ↥A × Equiv.Perm (Fin s) => codes p.1 p.2
  have one : Function.Injective pack := by
    rintro ⟨f,π⟩ ⟨g,σ⟩ eq
    change codes f π = codes g σ at eq
    have ef := spec f π
    rw [eq] at ef
    obtain ⟨v,hv,hf⟩ := ef
    obtain ⟨w,hw,hg⟩ := spec g σ
    have same : f = g := Subtype.ext
      (hf.symm.trans ((congrArg Term.eval (rigid hv hw (codes g σ).1)).trans hg))
    subst g
    rw [inj f eq]
  have bound := Fintype.card_le_of_injective pack one
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin,
    diagramCard] at bound
  exact bound


/-- An integral substitute for the lower side of Stirling's estimate. -/
theorem factorialBound (s : ℕ) : s^s ≤ 4^s * Nat.factorial s := by
  have h := Nat.factorial_mul_pow_sub_le_factorial (show s ≤ s+s by omega)
  rw [Nat.add_sub_cancel,← Nat.add_choose_mul_factorial_mul_factorial] at h
  have small : (s+s).choose s ≤ 4^s := by
    simpa only [pow_add,show 4 = (2:ℕ)*2 by rfl,mul_pow] using Nat.choose_le_two_pow (s+s) s
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos s)
  rw [Nat.mul_comm (s^s)]
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small))

theorem leadingCount (A : Finset (Table n)) (cap : ∀ f ∈ A, MCSP f s)
    (room : n+2 ≤ s) : A.card ≤ 2*s*(256*s)^s := by
  have bound := count A cap
  have size : n+s+2 ≤ 2*s := by omega
  have pos : 0 < s := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos s)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n := s))
  calc
    _ ≤ (2*s*(16*(2*s)^2)^s)*s^s := Nat.mul_le_mul_right _ (bound.trans
      (Nat.mul_le_mul size (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left size 2)) _)))
    _ ≤ (2*s*(16*(2*s)^2)^s)*(4^s*Nat.factorial s) :=
      Nat.mul_le_mul_left _ (factorialBound s)
    _ = _ := by
      rw [← mul_assoc,mul_assoc (2*s),← mul_pow,
        show 16*(2*s)^2*4 = 256*s*s by ring,mul_pow (256*s)]
      ring

theorem bitCount (A : Finset (Table n)) (cap : ∀ f ∈ A, MCSP f s)
    (room : n+2 ≤ s) (b : ℕ) (bits : s ≤ 2^b) :
    A.card ≤ 2^((b+9)*s) := by
  have head : 2*s ≤ 2^s := by
    have e : s-1 < 2^(s-1) := Nat.lt_two_pow_self
    have eq : 2^s = 2 * 2^(s-1) := by
      rw [← pow_succ' 2 (s-1),Nat.sub_add_cancel (by omega)]
    omega
  have item : 256*s ≤ 2^(b+8) := by
    rw [add_comm b 8,pow_add]
    exact Nat.mul_le_mul_left 256 bits
  apply le_trans (leadingCount A cap room)
  apply le_trans (Nat.mul_le_mul head (Nat.pow_le_pow_left item s))
  rw [← pow_mul,← pow_add,show s+(b+8)*s = (b+9)*s by ring]

end Research.DiagramCount

#print axioms Research.DiagramCount.readyMono
#print axioms Research.DiagramCount.addGate
#print axioms Research.DiagramCount.refEval
#print axioms Research.DiagramCount.collect
#print axioms Research.DiagramCount.pad
#print axioms Research.DiagramCount.exactDiagram
#print axioms Research.DiagramCount.rigid
#print axioms Research.DiagramCount.nameReady
#print axioms Research.DiagramCount.encode
#print axioms Research.DiagramCount.labelings
#print axioms Research.DiagramCount.diagramCard
#print axioms Research.DiagramCount.count
#print axioms Research.DiagramCount.factorialBound
#print axioms Research.DiagramCount.leadingCount
#print axioms Research.DiagramCount.bitCount
