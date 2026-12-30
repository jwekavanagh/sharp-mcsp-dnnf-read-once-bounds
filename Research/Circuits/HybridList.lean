import Research.Circuits.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.EquivFin

namespace Research.HybridCover
open Fintype Finset
variable {I X A T : Type} [Fintype I] [Fintype X] [Fintype A] [Fintype T]

def sign (b : Bool) : ℤ := if b then 8 else -8

def dot (x y : I → Bool) : ℤ := ∑ i, sign (x i) * sign (y i)

def Good (v : X → I → Bool) : Prop :=
  ∀ x y, x ≠ y → -(card I : ℤ) ≤ dot (v x) (v y) ∧ dot (v x) (v y) ≤ card I

theorem shortList [Nonempty X] (d : 0 < (card I : ℤ)) (v : X → I → Bool)
    (sep : Good v) (w : I → ℤ) (mass : ∀ i, w i ^ 2 ≤ 64) :
    ∃ f : Fin 21 → X, ∀ x, 16 * (card I : ℤ) ≤ ∑ i, w i * sign (v x i) →
      ∃ j, f j = x := by
  classical
  let P := fun x => 16 * (card I : ℤ) ≤ ∑ i, w i * sign (v x i)
  have energy := Crossing.list_energy (X := {x // P x})
    (fun x i => sign (v x.val i)) w (16 * card I) (card I) (64 * card I)
    (by omega) (by simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => mass i))
    (fun x => x.property) (by
      intro x
      have e (i : I) : sign (v x.val i) * sign (v x.val i) = 64 := by
        cases v x.val i <;> decide
      simp only [e, sum_const, card_univ, nsmul_eq_mul]
      linarith)
    (fun x y h => (sep x.val y (fun e => h (Subtype.ext e))).2)
  have size : card {x // P x} ≤ 21 := by
    by_contra! h
    have hh : 22 ≤ (card {x // P x} : ℤ) := by omega
    have key := mul_pos (mul_pos (show 0 < (card {x // P x} : ℤ) by omega)
      (show 0 < 3 * (card {x // P x} : ℤ) - 64 by omega)) (mul_pos d d)
    linarith only [energy, key]
  let e := (equivFin {x // P x}).toEmbedding.trans (Fin.castLEEmb size)
  refine ⟨Function.extend e Subtype.val (fun _ => Classical.arbitrary X), ?_⟩
  intro x hx
  exact ⟨e ⟨x,hx⟩, e.injective.extend_apply _ _ _⟩

#print axioms shortList
end Research.HybridCover
