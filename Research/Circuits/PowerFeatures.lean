import Research.Circuits.BilinearBias
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Research.PowerFeatures
open Research.RowPacking Research.BilinearBias Fintype Finset Polynomial
open scoped Classical

variable {k b : ℕ} {K Ω : Type} [Field K] [Algebra Bit K]

def combine (a : Fin k → Bit) (z : K) : K :=
  ∑ i, a i • z ^ i.val

theorem roots [Fintype K] (a : Fin k → Bit) (ha : a ≠ 0) :
    (univ.filter (fun z : K => combine a z = 0)).card ≤ k := by
  let P : K[X] := ∑ i : Fin k, monomial i.val (algebraMap Bit K (a i))
  have coeff (j : Fin k) : P.coeff j.val = algebraMap Bit K (a j) := by
    unfold P
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · exact coeff_monomial_same _ _
    · intro i _ hi
      exact coeff_monomial_of_ne _ (fun h => hi (Fin.ext h.symm))
    · simp
  have nonzero : P ≠ 0 := by
    intro h
    apply ha
    funext j
    have eq := coeff j
    rw [h,coeff_zero] at eq
    rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) (a j) with z|o
    · exact z
    · simp [o] at eq
  have deg : P.natDegree ≤ k := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans i.isLt.le
  refine le_trans (Finset.card_le_card ?_) (P.roots.toFinset_card_le.trans ((card_roots' _).trans deg))
  intro z hz
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots nonzero).mpr
  rw [IsRoot.def]
  simpa [P,eval_finsetSum,eval_monomial,combine,Algebra.smul_def] using (mem_filter.mp hz).2

def lift (e : K ≃ₗ[Bit] (Fin b → Bit)) (u : Ω → Fin b → Bit)
    (k : ℕ) (s : K × Ω) (i : Fin k) : Bit := dot (e (s.1 ^ i.val)) (u s.2)

theorem applyLift (e : K ≃ₗ[Bit] (Fin b → Bit)) (u : Ω → Fin b → Bit)
    (a : Fin k → Bit) (z : K) (x : Ω) :
    dot a (lift e u k (z,x)) = dot (e (combine a z)) (u x) := by
  simp only [dot,lift,combine,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def ErrorBound [Fintype Ω] (u : Ω → Fin b → Bit) (r : ℤ) :=
  ∀ a : Fin b → Bit, a ≠ 0 → 512 * |∑ x, chi (dot a (u x))| ≤ r * (card Ω : ℤ)

theorem extend [Fintype K] [Fintype Ω] (e : K ≃ₗ[Bit] (Fin b → Bit))
    (u : Ω → Fin b → Bit) (r : ℤ) (hr : 0 ≤ r) (hu : ErrorBound u r)
    (room : 512*k ≤ card K) : ErrorBound (lift e u k) (r+1) := by
  intro a ha
  let h (z : K) (x : Ω) := chi (dot (e (combine a z)) (u x))
  let bad := fun z : K => if combine a z = 0 then (1:ℤ) else 0
  have one (z : K) : 512 * |∑ x, h z x| ≤
      r * (card Ω : ℤ) + (512 * (card Ω : ℤ)) * bad z := by
    by_cases hz : combine a z = 0
    · have pos := mul_nonneg hr (Int.natCast_nonneg (card Ω))
      simp [h,bad,hz,dot,chi]
      linarith
    · simpa [h,bad,hz] using hu (e (combine a z)) (by simpa using hz)
  have num : 512 * ∑ z, bad z ≤ (card K : ℤ) := by
    simp only [bad, ← sum_filter, sum_const,nsmul_eq_mul,mul_one]
    have h₁ := roots (K := K) a ha
    omega
  rw [Fintype.sum_prod_type,card_prod,Nat.cast_mul]
  simp_rw [applyLift]
  have tri := Finset.abs_sum_le_sum_abs (fun z => ∑ x, h z x) univ
  have hi := sum_le_sum (s := univ) (fun z _ => one z)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hi
  change 512 * |∑ z, ∑ x, h z x| ≤ _
  linarith only [tri, hi, mul_le_mul_of_nonneg_right num (Int.natCast_nonneg (card Ω))]

theorem uniform (b : ℕ) : ErrorBound (fun x : Fin b → Bit => x) 0 := by
  intro a ha
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let d := fun i => if i = j then (1 : Bit) else 0
  have step (x : Fin b → Bit) : dot a (x - d) = dot a x - a j := by
    simp [dot,Pi.sub_apply,mul_sub,sum_sub_distrib,d]
  have e : ∑ x, chi (dot a x) = ∑ x, -(chi (dot a x)) := by
    rw [← Equiv.sum_comp (Equiv.subRight d) (fun x => chi (dot a x))]
    apply Finset.sum_congr rfl
    intro x _
    change chi (dot a (x-d)) = _
    rw [step,chi_sub]
    simp [show chi (a j) = -1 by simp [chi,hj]]
  rw [sum_neg_distrib] at e
  have z : ∑ x, chi (dot a x) = 0 := by omega
  simp [z]

theorem twice {L : Type} [Field L] [Algebra Bit L] [Fintype K] [Fintype L] {c : ℕ}
    (e : K ≃ₗ[Bit] (Fin b → Bit)) (f : L ≃ₗ[Bit] (Fin c → Bit))
    (large : 512*k ≤ card K) (inner : 512*b ≤ card L) :
    Bias (lift e (lift f (fun x : Fin c → Bit => x) b) k) := by
  have hi := extend f _ 0 (by decide) (uniform c) inner
  have ho := extend e _ _ (by decide) hi large
  intro a ha
  have := ho a ha
  omega

#print axioms Research.PowerFeatures.roots
#print axioms Research.PowerFeatures.applyLift
#print axioms Research.PowerFeatures.extend
#print axioms Research.PowerFeatures.uniform
#print axioms Research.PowerFeatures.twice
end Research.PowerFeatures
