import Research.Circuits.MinimumReader
import Research.Circuits.DiagramCount
import Mathlib.Data.Nat.Log

namespace Research.ExactReader
open Research.B2 Research.MinimumReader Fintype
open scoped Classical

abbrev Address (n : ℕ) := Fin n → Bool

noncomputable def yes (n s : ℕ) : Finset (Table n) :=
  Finset.univ.filter (fun x => MCSP x s)

theorem mem {n s : ℕ} (x : Table n) : x ∈ yes n s ↔ MCSP x s := by
  simp [yes]

noncomputable def size (mode : Bool) (n s : ℕ) :=
  minimum (I := Address n) mode (yes n s)

theorem addresses (n : ℕ) : card (Address n) = 2^n := by
  simp [Address]

variable {n s : ℕ}

theorem count (room : n+2 ≤ s) : (yes n s).card ≤ 2^((Nat.clog 2 s + 9)*s) :=
  DiagramCount.bitCount _ (fun x hx => (mem x).mp hx) room _ (Nat.le_pow_clog (by decide) s)

/- Adapted from the independent LinearRange supplement.
   The full and restricted ranges share the transfer from a count to size. -/
theorem leadingCount (A : Finset (Table n)) (cap : ∀ f ∈ A, MCSP f s)
    (hs : 3 ≤ s) (room : n ≤ 2*s) : A.card ≤ 4*s*(1024*s)^s := by
  have bound := DiagramCount.count A cap
  have size : n+s+2 ≤ 4*s := by omega
  have pos : 0 < s := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos s)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n := s))
  calc
    _ ≤ (4*s*(16*(4*s)^2)^s)*s^s := Nat.mul_le_mul_right _ (bound.trans
      (Nat.mul_le_mul size (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left size 2)) _)))
    _ ≤ (4*s*(16*(4*s)^2)^s)*(4^s*Nat.factorial s) :=
      Nat.mul_le_mul_left _ (DiagramCount.factorialBound s)
    _ = _ := by
      rw [← mul_assoc,mul_assoc (4*s),← mul_pow,
        show 16*(4*s)^2*4 = 1024*s*s by ring,mul_pow (1024*s)]
      ring

theorem bitCount (A : Finset (Table n)) (cap : ∀ f ∈ A, MCSP f s)
    (hs : 3 ≤ s) (room : n ≤ 2*s) (b : ℕ) (bits : s ≤ 2^b) :
    A.card ≤ 2^((b+12)*s) := by
  have half : 2*s ≤ 2^s := by
    have e : s-1 < 2^(s-1) := Nat.lt_two_pow_self
    have eq : 2^s = 2 * 2^(s-1) := by
      rw [← pow_succ' 2 (s-1),Nat.sub_add_cancel (by omega)]
    omega
  have head : 4*s ≤ 2^(2*s) := by
    have le : 2^(s+1) ≤ 2^(2*s) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at le
    omega
  have item : 1024*s ≤ 2^(b+10) := by
    rw [add_comm b 10,pow_add]
    exact Nat.mul_le_mul_left 1024 bits
  apply le_trans (leadingCount A cap hs room)
  apply le_trans (Nat.mul_le_mul head (Nat.pow_le_pow_left item s))
  rw [← pow_mul,← pow_add,show 2*s+(b+10)*s = (b+12)*s by ring]


theorem countWide (hs : 3 ≤ s) (room : n ≤ 2*s) : (yes n s).card ≤ 2^((Nat.clog 2 s + 12)*s) :=
  bitCount _ (fun x hx => (mem x).mp hx) hs room _ (Nat.le_pow_clog (by decide) s)

theorem upper (mode : Bool) {k : ℕ} (bound : (yes n s).card ≤ 2^((Nat.clog 2 s + k)*s)) :
    Nat.clog 2 (size mode n s) ≤ (Nat.clog 2 s + k)*s + n + 3 := by
  have h : size mode n s ≤ price (card (Address n)) (yes n s).card :=
    (optimal mode (yes n s)).2 _ (explicit mode (yes n s))
  rw [addresses] at h
  apply Nat.clog_le_of_le_pow
  refine h.trans ?_
  have hn : 1 ≤ 2^n := Nat.two_pow_pos _
  have hp : 1 ≤ (2:ℕ)^((Nat.clog 2 s + k)*s) := Nat.two_pow_pos _
  rw [pow_add, pow_add]
  unfold price
  nlinarith [Nat.mul_le_mul_right (2^n) bound,
    Nat.mul_le_mul_left ((2:ℕ)^((Nat.clog 2 s + k)*s)) hn]

theorem sparse (hn : 10 ≤ n) (cap : s*n^4 ≤ 2^n) :
    (Nat.clog 2 s + 12)*s ≤ 2^n / 4 := by
  have hi : s ≤ 2^n := (Nat.le_mul_of_pos_right _ (by positivity : 0 < n^4)).trans cap
  have logs := Nat.clog_le_of_le_pow hi
  have cost : 4*(Nat.clog 2 s + 12) ≤ n^4 := by
    have sq : 4*(Nat.clog 2 s + 12) ≤ n^2 := by nlinarith
    exact sq.trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  calc
    _ = s * (4 * (Nat.clog 2 s + 12)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left s cost).trans cap

/-- The only code hypothesis is an actual family of physical YES tables
    with the given separation. No hypothesis on a reader or on its cuts. -/
theorem lower {X : Type} [Fintype X] (mode : Bool) (hn : 10 ≤ n)
    {k : ℕ} (hk : k ≤ 12) (bound : (yes n s).card ≤ 2^((Nat.clog 2 s + k)*s)) (cap : s*n^4 ≤ 2^n)
    (v : X → Table n) (cheap : ∀ x, MCSP (v x) s) (sep : HybridCover.Good v) :
    2 * Nat.log 2 (card X) ≤ Nat.clog 2 (size mode n s) + (Nat.clog 2 s + k)*s + 10 := by
  by_cases empty : card X = 0
  · simp [empty]
  have dim : 8 ≤ card (Address n) := by
    rw [addresses]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ n by omega)
  have small : (yes n s).card ≤ 2^(card (Address n) / 4) := by
    rw [addresses]
    have le := (Nat.mul_le_mul_right s (show Nat.clog 2 s + k ≤ Nat.clog 2 s + 12 by omega)).trans (sparse hn cap)
    exact bound.trans (Nat.pow_le_pow_right (by decide) le)
  have h := (sandwich mode (yes n s) dim small v sep (fun x => (mem _).mpr (cheap x))).1
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [mul_comm 2, pow_mul, pow_add, pow_add, mul_assoc]
  exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 empty) 2).trans
    (h.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) (size mode n s))
      (Nat.mul_le_mul bound (by decide))))

/-- Uniform finite error bounds. The code may be any finite family. -/
theorem rate {X : Type} [Fintype X] (mode : Bool) (hn : 10 ≤ n)
    {k c : ℕ} (hk : k ≤ 12)
    (bound : (yes n s).card ≤ 2^((Nat.clog 2 s + k)*s))
    (reading : k*s + (n+3) ≤ c*s) (cap : s*n^4 ≤ 2^n)
    (v : X → Table n) (cheap : ∀ x, MCSP (v x) s) (sep : HybridCover.Good v)
    (loss : ℕ) (many : s * Nat.clog 2 s ≤ Nat.log 2 (card X) + loss) :
    s * Nat.clog 2 s ≤ Nat.clog 2 (size mode n s) + 2*loss + c*s ∧
    Nat.clog 2 (size mode n s) ≤ s * Nat.clog 2 s + c*s := by
  have h₁ := lower mode hn hk bound cap v cheap sep
  have h₂ := upper mode bound
  constructor <;> nlinarith

#print axioms Research.ExactReader.leadingCount
#print axioms Research.ExactReader.bitCount
#print axioms Research.ExactReader.countWide
#print axioms Research.ExactReader.rate
#print axioms Research.ExactReader.mem
#print axioms Research.ExactReader.addresses
#print axioms Research.ExactReader.count
#print axioms Research.ExactReader.upper
#print axioms Research.ExactReader.sparse
#print axioms Research.ExactReader.lower
end Research.ExactReader
