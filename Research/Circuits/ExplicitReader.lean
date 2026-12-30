import Research.Circuits.SupportDescent

namespace Research.ExplicitReader
open Research.SupportDescent

/-- A prefix disjunction, and for each proposed word a chain of partial
    equality checks and a literal bank. In query mode the bank is unused. -/
abbrev Node (D K : Nat) := Fin (K+1) ⊕ (Fin K × (Fin (D+1) ⊕ Fin D))

variable {I : Type} {D K : Nat}

def reject : Node D K := .inl 0
def chain (a : Fin K) (l : Fin (D+1)) : Node D K := .inr (a,.inl l)
def lit (a : Fin K) (j : Fin D) : Node D K := .inr (a,.inr j)
def choiceNode (D : Nat) (r : Fin (K+1)) : Node D K := .inl r

def height : Node D K → Nat
  | .inl r => if r.val = 0 then 0 else D + 2 + r.val
  | .inr (_, .inl l) => l.val + 1
  | .inr (_, .inr _) => 0

def area (e : Fin D → I) (mode : Bool) : Node D K → Region I
  | .inl r => fun _ => 0 < r.val
  | .inr (_, .inl l) => fun i => ∃ j : Fin D, j.val < l.val ∧ i = e j
  | .inr (_, .inr j) => fun i => mode = true ∧ i = e j

def value (e : Fin D → I) (w : Fin K → Word I) (mode : Bool) : Node D K → Word I → Prop
  | .inl r => fun x => ∃ a : Fin K, a.val < r.val ∧ x = w a
  | .inr (a,.inl l) => fun x => ∀ j : Fin D, j.val < l.val → x (e j) = w a (e j)
  | .inr (a,.inr j) => fun x => mode = true ∧ x (e j) = w a (e j)

def reader (e : Fin D → I) (w : Fin K → Word I) (mode : Bool) : Graph I (Node D K) :=
  ⟨.inl (Fin.last K), height, area e mode, value e w mode⟩

theorem recognizes (e : Fin D → I) (w : Fin K → Word I) (mode : Bool) (x : Word I) :
    (reader e w mode).holds (reader e w mode).root x ↔ ∃ a, x = w a := by
  change (∃ a : Fin K, a.val < K ∧ x = w a) ↔ _
  simp

theorem splitCheck (e : Fin D → I) (w : Fin K → Word I) (mode : Bool)
    (a : Fin K) (j : Fin D) (x : Word I) :
    (reader e w mode).holds (chain a j.succ) x ↔
      x (e j) = w a (e j) ∧ (reader e w mode).holds (chain a j.castSucc) x := by
  change (∀ i : Fin D, i.val < j.val+1 → x (e i) = w a (e i)) ↔
    _ ∧ (∀ i : Fin D, i.val < j.val → x (e i) = w a (e i))
  constructor
  · intro h
    exact ⟨h j (by omega),fun i hi => h i (by omega)⟩
  · rintro ⟨hj,h⟩ i hi
    by_cases eq : i = j
    · subst i; exact hj
    exact h i (by omega)

theorem splitArea (e : Fin D → I) (w : Fin K → Word I) (mode : Bool)
    (a : Fin K) (j : Fin D) (i : I) :
    (reader e w mode).supp (chain a j.succ) i ↔
      i = e j ∨ (reader e w mode).supp (chain a j.castSucc) i := by
  change (∃ k : Fin D, k.val < j.val+1 ∧ i = e k) ↔
    _ ∨ (∃ k : Fin D, k.val < j.val ∧ i = e k)
  constructor
  · rintro ⟨k,hk,rfl⟩
    by_cases eq : k = j
    · exact .inl (congrArg e eq)
    exact .inr ⟨k,by omega,rfl⟩
  · rintro (h|⟨k,hk,h⟩)
    · exact ⟨j,by omega,h⟩
    · exact ⟨k,by omega,h⟩

theorem valid (e : Fin D → I) (inj : ∀ a b, e a = e b → a = b) (onto : ∀ i, ∃ j, i = e j)
    (w : Fin K → Word I) (mode : Bool) (g : Node D K) :
    Step (reader e w mode) mode (!mode) g := by
  rcases g with r | ⟨a,l|j⟩
  · cases r using Fin.cases with
    | zero =>
      apply Step.terminal false
      · intro i; exact Nat.lt_irrefl 0
      · intro x; simp [reader,value]
    | succ a =>
      apply Step.fork (choiceNode D a.castSucc) (chain a (Fin.last D))
      · simp [reader,height,choiceNode]; split <;> omega
      · simp [reader,height,chain]; omega
      · intro i
        obtain ⟨j,hj⟩ := onto i
        exact ⟨fun _ => .inr ⟨j,j.isLt,hj⟩,fun _ => Nat.zero_lt_succ _⟩
      · intro x
        change (∃ k : Fin K, k.val < a.val+1 ∧ x = w k) ↔
          (∃ k : Fin K, k.val < a.val ∧ x = w k) ∨
            (∀ j : Fin D, j.val < D → x (e j) = w a (e j))
        constructor
        · rintro ⟨k,hk,rfl⟩
          by_cases eq : k = a
          · subst k; exact .inr (fun _ _ => rfl)
          exact .inl ⟨k,by omega,rfl⟩
        · rintro (⟨k,hk,h⟩|h)
          · exact ⟨k,by omega,h⟩
          · refine ⟨a,by omega,?_⟩
            funext i
            obtain ⟨j,rfl⟩ := onto i
            exact h j j.isLt
  · cases l using Fin.cases with
    | zero =>
      apply Step.terminal true
      · intro i; simp [reader,area]
      · intro x; simp [reader,value]
    | succ j =>
      have fresh : ¬ (reader e w mode).supp (chain a j.castSucc) (e j) := by
        rintro ⟨k,hk,h⟩
        have eq := inj j k h
        subst k
        exact Nat.lt_irrefl _ hk
      have smaller : height (chain a j.castSucc) < height (chain a j.succ) :=
        Nat.lt_succ_self _
      cases mode
      · cases h : w a (e j) with
        | false =>
          apply Step.test rfl (e j) reject (chain a j.castSucc)
          · exact Nat.zero_lt_succ _
          · exact smaller
          · exact ⟨Nat.lt_irrefl 0,fresh⟩
          · intro i
            change (reader e w false).supp (chain a j.succ) i ↔ _
            rw [splitArea]
            simp [reader,reject,area,chain]
          · intro x
            change (reader e w false).holds (chain a j.succ) x ↔ _
            rw [splitCheck, h]
            cases x (e j) <;> simp [reader, value, reject]
        | true =>
          apply Step.test rfl (e j) (chain a j.castSucc) reject
          · exact smaller
          · exact Nat.zero_lt_succ _
          · exact ⟨fresh,Nat.lt_irrefl 0⟩
          · intro i
            change (reader e w false).supp (chain a j.succ) i ↔ _
            rw [splitArea]
            simp [reader,reject,area,chain]
          · intro x
            change (reader e w false).holds (chain a j.succ) x ↔ _
            rw [splitCheck, h]
            cases x (e j) <;> simp [reader, value, reject]
      · apply Step.product rfl (lit a j) (chain a j.castSucc)
        · exact Nat.zero_lt_succ _
        · exact smaller
        · rintro i ⟨_,hi⟩
          subst i
          exact fresh
        · intro i
          change (reader e w true).supp (chain a j.succ) i ↔ _
          rw [splitArea]
          simp [reader,area,lit,chain]
        · intro x
          change (reader e w true).holds (chain a j.succ) x ↔ _
          rw [splitCheck]
          simp [reader,value,lit,chain]
  · cases mode
    · apply Step.terminal false
      · intro i; simp [reader,area]
      · intro x; simp [reader,value]
    · apply Step.literal rfl (e j) (w a (e j))
      · intro i; simp [reader,area]
      · intro x; simp [reader,value]

#print axioms Research.ExplicitReader.recognizes
#print axioms Research.ExplicitReader.valid
end Research.ExplicitReader
