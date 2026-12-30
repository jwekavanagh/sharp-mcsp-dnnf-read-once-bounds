import Research.Circuits.SharpReader
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Research.ReaderAsymptotic
open Research.ExactReader Research.SharpReader

variable {n s : ℕ}

theorem rounding (k : ℕ) (hk : 0 < k) :
    Real.logb 2 k ≤ (Nat.clog 2 k : ℝ) ∧
      (Nat.clog 2 k : ℝ) ≤ Real.logb 2 k + 1 := by
  rw [← Real.natCeil_logb_natCast]
  norm_num
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num)
    (by exact_mod_cast hk))).le⟩

theorem errorOf (mode : Bool) {c : ℕ} (hs : 1 ≤ s)
    (bounds : s * Nat.clog 2 s ≤ Nat.clog 2 (size mode n s) +
      (20 * Nat.clog 2 (Nat.clog 2 s) + (20+c))*s ∧
      Nat.clog 2 (size mode n s) ≤ s * Nat.clog 2 s + c*s) :
    |Real.logb 2 (size mode n s) - s * Real.logb 2 s| ≤
      (20 * (Nat.clog 2 (Nat.clog 2 s) : ℝ) + (21+(c : ℝ))) * s := by
  obtain ⟨l,u⟩ := bounds
  have ll : (s : ℝ) * Nat.clog 2 s ≤ (Nat.clog 2 (size mode n s) : ℝ) +
      (20 * (Nat.clog 2 (Nat.clog 2 s) : ℝ) + (20+(c : ℝ))) * s := by exact_mod_cast l
  have uu : (Nat.clog 2 (size mode n s) : ℝ) ≤
      (s : ℝ) * Nat.clog 2 s + (c : ℝ)*s := by exact_mod_cast u
  obtain ⟨a,b⟩ := rounding s hs
  obtain ⟨w,d⟩ := rounding _ (positive mode n s)
  have one : (1:ℝ) ≤ s := by exact_mod_cast hs
  have sn : 0 ≤ (s:ℝ) := by positivity
  apply abs_le.mpr
  constructor
  · linarith only [ll, d, mul_le_mul_of_nonneg_left a sn,one]
  · have pos : 0 ≤ (Nat.clog 2 (Nat.clog 2 s) : ℝ) * s := by positivity
    linarith only [uu,w,mul_le_mul_of_nonneg_left b sn,pos,sn]

theorem error (mode : Bool) (hn : 10 ≤ n) (lo : n + 3 ≤ s) (cap : s*n^4 ≤ 2^n)
    (large : 128 ≤ Nat.clog 2 (Nat.clog 2 s)) :
    |Real.logb 2 (size mode n s) - s * Real.logb 2 s| ≤
      (20 * (Nat.clog 2 (Nat.clog 2 s) : ℝ) + 31) * s := by
  have h := errorOf mode (c := 10) (by omega : 1 ≤ s) (sharp mode hn lo cap large)
  norm_num at h
  exact h

theorem errorWide (mode : Bool) (hn : 10 ≤ n) (lo : n ≤ 2*s) (cap : s*n^4 ≤ 2^n)
    (large : 128 ≤ Nat.clog 2 (Nat.clog 2 s)) :
    |Real.logb 2 (size mode n s) - s * Real.logb 2 s| ≤
      (20 * (Nat.clog 2 (Nat.clog 2 s) : ℝ) + 36) * s := by
  have h := errorOf mode (c := 15) (by omega : 1 ≤ s) (sharpWide mode hn lo cap large)
  norm_num at h
  exact h

/-- Uniform relative error, with one threshold valid for every cap and both modes. -/
theorem uniform (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℕ, n ≤ 2*s → s*n^4 ≤ 2^n → ∀ mode : Bool,
      |Real.logb 2 (size mode n s) - s * Real.logb 2 s| ≤ ε * (s * Real.logb 2 s) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1/ε)
  have er := (div_lt_iff₀ he).mp hr
  refine ⟨2 * (threshold (2*r) + 3),?_⟩
  intro n hn s lo cap mode
  have hs : threshold (2*r) + 3 ≤ s := by omega
  obtain ⟨ht,big,le'⟩ := precision (le_refl (threshold (2*r))) hs
  have ten : 10 ≤ n := by omega
  have le : r * (20 * Nat.clog 2 (Nat.clog 2 s) + 36) + 1 ≤ Nat.clog 2 s := by
    nlinarith only [le', Nat.zero_le r, Nat.zero_le (Nat.clog 2 (Nat.clog 2 s))]
  have a : (r : ℝ) * (20 * (Nat.clog 2 (Nat.clog 2 s) : ℝ) + 36) + 1 ≤
      (Nat.clog 2 s : ℝ) := by exact_mod_cast le
  let L : ℝ := 20 * (Nat.clog 2 (Nat.clog 2 s) : ℝ) + 36
  have h : (r:ℝ)*L ≤ Real.logb 2 s := by
    have := (rounding s (by nlinarith)).2
    unfold L
    linarith only [a,this]
  refine (errorWide mode ten lo cap big).trans ?_
  change L * (s:ℝ) ≤ _
  have aux := mul_le_mul_of_nonneg_right er.le (show 0 ≤ L by unfold L; positivity)
  have main : L ≤ ε * Real.logb 2 s := by
    linarith only [aux,mul_le_mul_of_nonneg_left h he.le]
  exact (mul_le_mul_of_nonneg_right main (Nat.cast_nonneg s)).trans (by ring_nf; exact le_rfl)

theorem requested (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℕ, n ≤ 2*s → s*n^40 ≤ 2^n →
      |Real.logb 2 (size true n s) - s * Real.logb 2 s| ≤ ε * (s * Real.logb 2 s) ∧
      |Real.logb 2 (size false n s) - s * Real.logb 2 s| ≤ ε * (s * Real.logb 2 s) := by
  obtain ⟨N,h⟩ := uniform ε he
  refine ⟨N+1,?_⟩
  intro n hn s lo cap
  have wide := (Nat.mul_le_mul_left s (Nat.pow_le_pow_right
    (show 0 < n by omega) (by decide : 4 ≤ 40))).trans cap
  exact ⟨h n (by omega) s lo wide true,h n (by omega) s lo wide false⟩

/-- A convenient cutoff to put the specific threshold n − 1 under the cap. -/
theorem poly_le_exp {n : ℕ} (hn : 32 ≤ n) : n^5 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have step := Nat.pow_le_pow_left (show 10*(n+1) ≤ 11*n by omega) 5
    rw [mul_pow, mul_pow] at step
    rw [pow_succ 2 n]
    omega

/-- At s = n − 1, no additional cap assumption is needed. -/
theorem predecessor (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ mode : Bool,
      |Real.logb 2 (size mode n (n-1)) - (↑(n-1 : ℕ) : ℝ) * Real.logb 2 (↑(n-1 : ℕ) : ℝ)| ≤
        ε * ((↑(n-1 : ℕ) : ℝ) * Real.logb 2 (↑(n-1 : ℕ) : ℝ)) := by
  obtain ⟨N,hu⟩ := uniform ε he
  refine ⟨max N 32,?_⟩
  intro n hn mode
  apply hu n (by omega) (n-1) (by omega) _ mode
  calc
    (n-1)*n^4 ≤ n*n^4 := Nat.mul_le_mul_right _ (by omega)
    _ = n^5 := by ring
    _ ≤ 2^n := poly_le_exp (by omega)

#print axioms Research.ReaderAsymptotic.errorOf
#print axioms Research.ReaderAsymptotic.errorWide
#print axioms Research.ReaderAsymptotic.poly_le_exp
#print axioms Research.ReaderAsymptotic.predecessor
#print axioms Research.ReaderAsymptotic.rounding
#print axioms Research.ReaderAsymptotic.error
#print axioms Research.ReaderAsymptotic.uniform
#print axioms Research.ReaderAsymptotic.requested
end Research.ReaderAsymptotic
