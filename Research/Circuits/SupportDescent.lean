/- A support descent for decomposable circuits and read-once programs.
   No smoothing, trace enumeration or circuit conversion is required. -/
namespace Research.SupportDescent

variable {I G : Type}
abbrev Word (I : Type) := I → Bool
abbrev Region (I : Type) := I → Prop
def Agree (p : Region I) (x y : Word I) := ∀ i, p i → x i = y i

/-- A topologically ranked graph. Gates can have arbitrary fanout. -/
structure Graph (I G : Type) where
  root : G
  level : G → Nat
  supp : G → Region I
  holds : G → Word I → Prop

/-- Local equations also specify the syntactic supports.
    Disabling tests gives a DNNF. Disabling products and literals gives
    a query/guess DAG with no repeated test on any directed path. -/
inductive Step (C : Graph I G) (products tests : Bool) (g : G) : Prop
  | terminal (b : Bool) (s : ∀ i, ¬ C.supp g i)
      (v : ∀ x, C.holds g x ↔ b = true)
  | literal (enabled : products = true) (j : I) (b : Bool)
      (s : ∀ i, C.supp g i ↔ i = j) (v : ∀ x, C.holds g x ↔ x j = b)
  | fork (a b : G) (la : C.level a < C.level g) (lb : C.level b < C.level g)
      (s : ∀ i, C.supp g i ↔ C.supp a i ∨ C.supp b i)
      (v : ∀ x, C.holds g x ↔ C.holds a x ∨ C.holds b x)
  | product (enabled : products = true)
      (a b : G) (la : C.level a < C.level g) (lb : C.level b < C.level g)
      (disj : ∀ i, C.supp a i → ¬ C.supp b i)
      (s : ∀ i, C.supp g i ↔ C.supp a i ∨ C.supp b i)
      (v : ∀ x, C.holds g x ↔ C.holds a x ∧ C.holds b x)
  | test (enabled : tests = true) (j : I)
      (a b : G) (la : C.level a < C.level g) (lb : C.level b < C.level g)
      (fresh : ¬ C.supp a j ∧ ¬ C.supp b j)
      (s : ∀ i, C.supp g i ↔ i = j ∨ C.supp a i ∨ C.supp b i)
      (v : ∀ x, C.holds g x ↔ if x j then C.holds a x else C.holds b x)

def DNNF (C : Graph I G) := ∀ g, Step C true false g
def Program (C : Graph I G) := ∀ g, Step C false true g

variable {C : Graph I G} {p t : Bool}

theorem locality (ok : ∀ g, Step C p t g) (g : G) (x y : Word I)
    (eq : Agree (C.supp g) x y) : C.holds g x ↔ C.holds g y := by
  induction g using (measure C.level).wf.induction with
  | h g ih =>
    cases ok g with
    | terminal b s v => rw [v, v]
    | literal _ j b s v => rw [v, v, eq j ((s j).mpr rfl)]
    | fork a b la lb s v | product _ a b la lb _ s v =>
      rw [v, v, ih a la (fun i hi => eq i ((s i).mpr (.inl hi))),
        ih b lb (fun i hi => eq i ((s i).mpr (.inr hi)))]
    | test _ j a b la lb _ s v =>
      rw [v, v, eq j ((s j).mpr (.inl rfl)),
        ih a la (fun i hi => eq i ((s i).mpr (.inr (.inl hi)))),
        ih b lb (fun i hi => eq i ((s i).mpr (.inr (.inr hi))))]

structure Measure (I : Type) where
  D : Nat
  size : Region I → Nat
  large : 8 ≤ D
  empty : ∀ u, (∀ i, ¬ u i) → size u = 0
  single : ∀ u j, (∀ i, u i ↔ i = j) → size u ≤ 1
  cover : ∀ u a b, (∀ i, u i → a i ∨ b i) → size u ≤ size a + size b
  compl : ∀ u, size u + size (fun i => ¬ u i) = D

/-- Every certificate of acceptance fixes at least three quarters of the input. -/
def Sparse (C : Graph I G) (m : Measure I) :=
  ∀ (x : Word I) (u : Region I),
    (∀ y, Agree u x y → C.holds C.root y) → 3*m.D ≤ 4 * m.size u

def Context (C : Graph I G) (x : Word I) (g : G) :=
  C.holds g x ∧ ∀ y, Agree (fun i => ¬ C.supp g i) x y →
    C.holds g y → C.holds C.root y

variable {m : Measure I} {x : Word I} {g : G}

/-- Even a large jump at a disjunction or guess cannot skip the target
    interval. The parent exterior and the child support certify acceptance. -/
theorem jump (ok : ∀ g, Step C p t g) (sparse : Sparse C m)
    (ctx : Context C x g) (big : 3*m.D < 4*m.size (C.supp g))
    (a : G) (ha : C.holds a x)
    (guard : Region I) (small : m.size guard ≤ 1)
    (step : ∀ y, Agree guard x y → C.holds a y → C.holds g y) :
    m.D ≤ 4*m.size (C.supp a) := by
  let outside := fun i => ¬ C.supp g i
  let inside := fun i => guard i ∨ C.supp a i
  let u := fun i => outside i ∨ inside i
  have cert : 3*m.D ≤ 4*m.size u := by
    apply sparse x
    intro y e
    apply ctx.2 y (fun i hi => e i (.inl hi))
    apply step y (fun i hi => e i (.inr (.inl hi)))
    exact (locality ok a x y (fun i hi => e i (.inr (.inr hi)))).mp ha
  have h₁ := m.cover u outside inside (fun _ h => h)
  have h₂ := m.cover inside guard (C.supp a) (fun _ h => h)
  have h₃ : m.size (C.supp g) + m.size outside = m.D := m.compl _
  have := m.large
  omega

theorem descend (ok : ∀ g, Step C p t g) (sparse : Sparse C m)
    (ctx : Context C x g) (big : 3*m.D < 4*m.size (C.supp g)) :
    ∃ a, C.level a < C.level g ∧ Context C x a ∧ m.D ≤ 4*m.size (C.supp a) := by
  have large := m.large
  have next (a : G) (lt : C.level a < C.level g) (sub : ∀ i, C.supp a i → C.supp g i)
      (ha : C.holds a x) (lift : ∀ y, Agree (fun i => ¬ C.supp a i) x y →
        C.holds a y → C.holds g y) (lo : m.D ≤ 4*m.size (C.supp a)) :
      ∃ a, C.level a < C.level g ∧ Context C x a ∧ m.D ≤ 4*m.size (C.supp a) := by
    refine ⟨a,lt,⟨ha,?_⟩,lo⟩
    intro y e hy
    exact ctx.2 y (fun i hi => e i (fun h => hi (sub i h))) (lift y e hy)
  cases ok g with
  | terminal b s v =>
    have := m.empty _ s
    omega
  | literal _ j b s v =>
    have := m.single _ j s
    omega
  | fork a b la lb s v =>
    have tiny : m.size (fun _ => False) ≤ 1 := by
      rw [m.empty _ (fun _ h => h)]; decide
    rcases (v x).mp ctx.1 with ha | hb
    · exact next a la (fun i h => (s i).mpr (.inl h)) ha
        (fun y _ h => (v y).mpr (.inl h))
        (jump ok sparse ctx big a ha _ tiny (fun y _ h => (v y).mpr (.inl h)))
    · exact next b lb (fun i h => (s i).mpr (.inr h)) hb
        (fun y _ h => (v y).mpr (.inr h))
        (jump ok sparse ctx big b hb _ tiny (fun y _ h => (v y).mpr (.inr h)))
  | product _ a b la lb disj s v =>
    obtain ⟨ha,hb⟩ := (v x).mp ctx.1
    by_cases h : m.D ≤ 4*m.size (C.supp a)
    · refine next a la (fun i hi => (s i).mpr (.inl hi)) ha ?_ h
      intro y e hy
      exact (v y).mpr ⟨hy, (locality ok b x y
        (fun i hi => e i (fun h' => disj i h' hi))).mp hb⟩
    · have both := m.cover (C.supp g) (C.supp a) (C.supp b) (fun i => (s i).mp)
      refine next b lb (fun i hi => (s i).mpr (.inr hi)) hb ?_ (by omega)
      intro y e hy
      exact (v y).mpr ⟨(locality ok a x y (fun i hi => e i (disj i hi))).mp ha, hy⟩
  | test _ j a b la lb fresh s v =>
    have tiny := m.single (fun i => i = j) j (fun _ => Iff.rfl)
    have hx := (v x).mp ctx.1
    split at hx
    · rename_i h
      have lift (y : Word I) (e : Agree (fun i => i = j) x y) (hy : C.holds a y) :
          C.holds g y := (v y).mpr (by rw [← e j rfl, ite_eq_left h]; exact hy)
      exact next a la (fun i hi => (s i).mpr (.inr (.inl hi))) hx
        (fun y e => lift y (by intro i hi; subst i; exact e j fresh.1))
        (jump ok sparse ctx big a hx _ tiny lift)
    · rename_i h
      have lift (y : Word I) (e : Agree (fun i => i = j) x y) (hy : C.holds b y) :
          C.holds g y := (v y).mpr (by rw [← e j rfl, ite_eq_right h]; exact hy)
      exact next b lb (fun i hi => (s i).mpr (.inr (.inr hi))) hx
        (fun y e => lift y (by intro i hi; subst i; exact e j fresh.2))
        (jump ok sparse ctx big b hx _ tiny lift)

def Balanced (m : Measure I) (u : Region I) :=
  m.D ≤ 4*m.size u ∧ m.D ≤ 4*m.size (fun i => ¬ u i)

theorem selectGate (ok : ∀ g, Step C p t g) (sparse : Sparse C m)
    (hx : C.holds C.root x) : ∃ g, Context C x g ∧ Balanced m (C.supp g) := by
  have go (g : G) (ctx : Context C x g) (lo : m.D ≤ 4*m.size (C.supp g)) :
      ∃ a, Context C x a ∧ Balanced m (C.supp a) := by
    induction g using (measure C.level).wf.induction with
    | h g ih =>
      by_cases big : 3*m.D < 4*m.size (C.supp g)
      · obtain ⟨a,lt,h,ha⟩ := descend ok sparse ctx big
        exact ih a lt h ha
      · have := m.compl (C.supp g)
        exact ⟨g,ctx,lo,by omega⟩
  apply go C.root ⟨hx,fun _ _ h => h⟩
  have := sparse x (C.supp C.root) (fun y e => (locality ok C.root x y e).mp hx)
  omega

/-- Each selected gate serves every pair assigned to it, including when
    different selected gates have unrelated support partitions. -/
theorem graft (ok : ∀ g, Step C p t g) {y z : Word I}
    (hx : Context C x g) (hy : Context C y g)
    (inner : Agree (C.supp g) x z) (outer : Agree (fun i => ¬ C.supp g i) y z) :
    C.holds C.root z := hy.2 z outer ((locality ok g x z inner).mp hx.1)

/-- A certificate injects every completion of the free coordinates into
    the accepted set. The map needs no circuit normalization. -/
theorem completions (u : Region I)
    (cert : ∀ y, Agree u x y → C.holds C.root y) :
    ∃ f : Word {i // ¬ u i} → {y // C.holds C.root y},
      ∀ a b, f a = f b → a = b := by
  classical
  let fill (a : Word {i // ¬ u i}) (i : I) :=
    if h : u i then x i else a ⟨i,h⟩
  have valid (a) : C.holds C.root (fill a) := by
    apply cert
    intro i hi
    simp [fill, hi]
  refine ⟨fun a => ⟨fill a, valid a⟩, ?_⟩
  intro a b eq
  have e : fill a = fill b := congrArg Subtype.val eq
  funext i
  simpa [fill, i.property] using congrFun e i.val

/-- Only selected gates must be balanced. This formulation also permits
    an empty set of codewords. -/
theorem cover {X : Type} (ok : ∀ g, Step C p t g) (sparse : Sparse C m)
    (v : X → Word I) (yes : ∀ a, C.holds C.root (v a)) :
    ∃ code : X → {g // Balanced m (C.supp g)}, ∀ a b, code a = code b →
      ∀ z, Agree (C.supp (code a).val) (v a) z →
        Agree (fun i => ¬ C.supp (code a).val i) (v b) z →
        C.holds C.root z := by
  have existsGate (a : X) : ∃ g : {g // Balanced m (C.supp g)}, Context C (v a) g.val := by
    obtain ⟨g,h,bal⟩ := selectGate ok sparse (yes a)
    exact ⟨⟨g,bal⟩,h⟩
  let code := fun a => Classical.choose (existsGate a)
  have hc (a : X) : Context C (v a) (code a).val := Classical.choose_spec (existsGate a)
  refine ⟨code, ?_⟩
  intro a b e z hin hout
  have hb := hc b
  rw [← e] at hb
  exact graft ok (hc a) hb hin hout

#print axioms Research.SupportDescent.locality
#print axioms Research.SupportDescent.jump
#print axioms Research.SupportDescent.descend
#print axioms Research.SupportDescent.selectGate
#print axioms Research.SupportDescent.graft
#print axioms Research.SupportDescent.completions
#print axioms Research.SupportDescent.cover
end Research.SupportDescent
