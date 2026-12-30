import Research.Circuits.RowPacking
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Research.BilinearBias
open Research.RowPacking Fintype Finset
open scoped Classical

variable {I J X Y : Type}

def chi (b : Bit) : ℤ := if b = 0 then 1 else -1

theorem chi_sub : ∀ a b : Bit, chi (a-b) = chi a * chi b := by decide

def dot [Fintype I] (a b : I → Bit) := ∑ i, a i * b i

def Bias [Fintype I] [Fintype X] (u : X → I → Bit) :=
  ∀ a : I → Bit, a ≠ 0 → 256 * |∑ x, chi (dot a (u x))| ≤ (card X : ℤ)

def act [Fintype J] (B : Array2 I J) (v : J → Bit) := fun i => dot (B i) v

def form [Fintype I] [Fintype J] (B : Array2 I J) (u : I → Bit) (v : J → Bit) :=
  dot (act B v) u

variable [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

theorem dot_sub (a b u : I → Bit) : dot (a-b) u = dot a u - dot b u := by
  simp [dot,sub_mul,sum_sub_distrib]

theorem form_sub (A B : Array2 I J) (u : I → Bit) (v : J → Bit) :
    form (A-B) u v = form A u v - form B u v := by
  have e : act (A-B) v = act A v - act B v := by
    funext i
    exact dot_sub _ _ _
  unfold form
  rw [e,dot_sub]

theorem energy (v : Y → J → Bit) (hv : Bias v) (a : Slot → J → Bit)
    (inj : Function.Injective a) :
    256 * (∑ y, (∑ k, chi (dot (a k) (v y)))^2) ≤ 49152 * (card Y : ℤ) := by
  let t := fun k y => chi (dot (a k) (v y))
  have pair (k l : Slot) :
      256 * (∑ y, t k y * t l y) ≤
        (if k = l then 256 * (card Y : ℤ) else 0) + (card Y : ℤ) := by
    by_cases e : k = l
    · subst l
      have one (y : Y) : t k y * t k y = 1 := by unfold t chi; split <;> decide
      simp only [one, sum_const,card_univ,nsmul_eq_mul, mul_one,ite_true]
      omega
    · have h := hv (a k - a l) (sub_ne_zero.mpr (fun he => e (inj he)))
      have le := le_abs_self (∑ y, chi (dot (a k - a l) (v y)))
      simp only [dot_sub,chi_sub] at h le
      simp only [t,ite_eq_right e, zero_add]
      omega
  have row (k : Slot) : 256 * (∑ y, t k y * ∑ l, t l y) ≤ 384 * (card Y : ℤ) := by
    simp only [mul_sum]
    rw [sum_comm]
    have add := sum_le_sum (s := univ) (fun l _ => pair k l)
    simp only [mul_sum] at add
    refine add.trans ?_
    simp [sum_add_distrib,Slot]
    omega
  have total := sum_le_sum (s := univ) (fun k _ => row k)
  rw [← mul_sum,sum_comm] at total
  simp only [← sum_mul,sum_const,card_univ,nsmul_eq_mul] at total
  rw [show (card Slot : ℤ) = 128 by simp [Slot]] at total
  simp only [sq]
  exact total.trans (by linarith)

theorem kernel (v : Y → J → Bit) (hv : Bias v) (B : Array2 I J) (spread : Spread B) :
    256 * (∑ y, if act B (v y) = 0 then (1:ℤ) else 0) ≤ 3 * (card Y : ℤ) := by
  obtain ⟨r,hr⟩ := spread
  have e := energy v hv (fun k => B (r k)) hr
  have point (y : Y) :
      16384 * (if act B (v y) = 0 then (1:ℤ) else 0) ≤
      (∑ k, chi (dot (B (r k)) (v y)))^2 := by
    split
    · rename_i h
      have hh (k : Slot) : dot (B (r k)) (v y) = 0 := congrFun h (r k)
      simp [hh,chi,Slot]
    · simpa using sq_nonneg (∑ k, chi (dot (B (r k)) (v y)))
  have s := sum_le_sum (s := univ) (fun y _ => point y)
  rw [← mul_sum] at s
  linarith

theorem correlation (u : X → I → Bit) (v : Y → J → Bit) (hu : Bias u) (hv : Bias v)
    (B : Array2 I J) (spread : Spread B) :
    64 * |∑ y, ∑ x, chi (form B (u x) (v y))| ≤ (card X : ℤ) * card Y := by
  let hit := fun y => if act B (v y) = 0 then (1:ℤ) else 0
  have each (y : Y) :
      256 * |∑ x, chi (form B (u x) (v y))| ≤
        (card X : ℤ) + 256 * (card X : ℤ) * hit y := by
    by_cases h : act B (v y) = 0
    · simp [form,h,hit,dot,chi]
    · simpa [form,hit,h] using hu (act B (v y)) h
  have s := sum_le_sum (s := univ) (fun y _ => each y)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at s
  have k : 256 * ∑ y, hit y ≤ 3 * (card Y : ℤ) := kernel v hv B spread
  have tri := Finset.abs_sum_le_sum_abs (fun y => ∑ x, chi (form B (u x) (v y))) univ
  linarith only [s,tri,mul_le_mul_of_nonneg_left k (Int.natCast_nonneg (card X))]

#print axioms Research.BilinearBias.chi_sub
#print axioms Research.BilinearBias.dot_sub
#print axioms Research.BilinearBias.form_sub
#print axioms Research.BilinearBias.energy
#print axioms Research.BilinearBias.kernel
#print axioms Research.BilinearBias.correlation
end Research.BilinearBias
