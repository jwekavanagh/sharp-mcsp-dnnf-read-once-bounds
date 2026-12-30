import Research.Circuits.BilinearBias
import Research.Circuits.HybridList

namespace Research.FeatureCode
open Research.RowPacking Research.BilinearBias Fintype
open scoped Classical

variable {I J X Y Z D : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype D]

def bit (x : Bit) := decide (x ≠ 0)

theorem signs : ∀ a b : Bit, HybridCover.sign (bit a) * HybridCover.sign (bit b) =
    64 * chi (a-b) := by decide

def word (u : D → I → Bit) (v : D → J → Bit) (B : Array2 I J) (d : D) :=
  bit (form B (u d) (v d))

/-- The unused part of the address may have any finite size. -/
theorem good (e : D ≃ Y × X × Z) (u : X → I → Bit) (v : Y → J → Bit)
    (hu : Bias u) (hv : Bias v) (S : Finset (Array2 I J)) (hs : Separated S) :
    HybridCover.Good (fun A : ↥S =>
      word (fun d => u (e d).2.1) (fun d => v (e d).1) A.val) := by
  intro A B ne
  have sep := hs A.val A.property B.val B.property (fun h => ne (Subtype.ext h))
  have h := correlation u v hu hv _ sep
  let f (y : Y) (x : X) := chi (form (A.val-B.val) (u x) (v y))
  have bound : 64 * |∑ y, ∑ x, f y x| ≤ (card X : ℤ)*card Y := h
  apply abs_le.mp
  unfold HybridCover.dot
  rw [Fintype.sum_equiv e _ (fun t => 64 * f t.1 t.2.1)
    (by intro d; simp only [word,signs,f,form_sub])]
  rw [card_congr e,card_prod,card_prod]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum,Nat.cast_mul]
  rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _),
    abs_of_nonneg (by decide : (0 : ℤ) ≤ 64)]
  linarith only [mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg (card Z))]

#print axioms Research.FeatureCode.signs
#print axioms Research.FeatureCode.good
end Research.FeatureCode
