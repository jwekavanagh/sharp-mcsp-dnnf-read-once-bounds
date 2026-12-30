import Research.Circuits.AdaptiveBound
import Research.Circuits.ExplicitReader
import Mathlib.Data.Fintype.Sum

namespace Research.MinimumReader
open Research.SupportDescent Research.ExplicitReader Research.AdaptiveBound Fintype
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X]

/-- True selects binary DNNFs, false selects binary query/guess programs.
    Every node, including terminals, is charged. -/
def Realizes (mode : Bool) (A : Finset (Word I)) (s : ℕ) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (C : Graph I G),
    (∀ g, Step C mode (!mode) g) ∧ accepted C = A ∧ card G = s

def price (D K : ℕ) := K + 1 + K * (D + 1 + D)

theorem explicit (mode : Bool) (A : Finset (Word I)) :
    Realizes mode A (price (card I) A.card) := by
  let e := (equivFin I).symm
  let f := (equivFinOfCardEq (Fintype.card_coe A)).symm
  let w := fun a => (f a).val
  refine ⟨Node (card I) A.card, inferInstance, reader e w mode,
    valid e (fun _ _ h => e.injective h)
      (fun i => ⟨e.symm i,(e.apply_symm_apply i).symm⟩) w mode, ?_, ?_⟩
  · ext x
    simp only [accepted, Finset.mem_filter, Finset.mem_univ, true_and, recognizes]
    constructor
    · rintro ⟨a,rfl⟩
      exact (f a).property
    · intro hx
      exact ⟨f.symm ⟨x,hx⟩,by simp [w]⟩
  · simp [Node, price]

theorem existsSize (mode : Bool) (A : Finset (Word I)) : ∃ s, Realizes mode A s :=
  ⟨_, explicit mode A⟩

noncomputable def minimum (mode : Bool) (A : Finset (Word I)) :=
  Nat.find (existsSize mode A)

theorem optimal (mode : Bool) (A : Finset (Word I)) :
    Realizes mode A (minimum mode A) ∧ ∀ s, Realizes mode A s → minimum mode A ≤ s :=
  ⟨Nat.find_spec (existsSize mode A),fun _ hs => Nat.find_min' (existsSize mode A) hs⟩

theorem sandwich (mode : Bool) (A : Finset (Word I))
    (big : 8 ≤ card I) (small : A.card ≤ 2^(card I / 4))
    (v : X → Word I) (sep : HybridCover.Good v) (yes : ∀ x, v x ∈ A) :
    card X ^ 2 ≤ minimum mode A * (A.card * 882) ∧
    minimum mode A ≤ price (card I) A.card := by
  obtain ⟨⟨G,fg,C,ok,eq,h⟩,best⟩ := optimal mode A
  refine ⟨?_,best _ (explicit mode A)⟩
  have le : (accepted C).card ≤ 2^(card I / 4) := by rw [eq]; exact small
  have allYes (x : X) : C.holds C.root (v x) := by
    have mem := yes x
    rw [← eq] at mem
    exact (Finset.mem_filter.mp mem).2
  have bound := lower C ok big le v sep allYes
  rw [eq,h] at bound
  exact bound

#print axioms Research.MinimumReader.explicit
#print axioms Research.MinimumReader.optimal
#print axioms Research.MinimumReader.sandwich
end Research.MinimumReader
