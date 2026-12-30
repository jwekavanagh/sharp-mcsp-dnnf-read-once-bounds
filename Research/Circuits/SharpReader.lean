import Research.Circuits.ReaderScale
import Research.Circuits.ExactReader

namespace Research.SharpReader
open Research.ExactReader Fintype

variable {n s r : ℕ}

theorem positive (mode : Bool) (n s : ℕ) : 0 < size mode n s := by
  obtain ⟨G,fg,C,_,_,h⟩ := (MinimumReader.optimal mode (yes n s)).1
  unfold size
  rw [← h]
  exact Fintype.card_pos_iff.mpr ⟨C.root⟩

/-- Finite sharp bound for both minima, with no remaining code hypotheses. -/
theorem sharpOf (mode : Bool) (hn : 10 ≤ n) (hs : 1 < s) {k c : ℕ} (hk : k ≤ 12)
    (bound : (yes n s).card ≤ 2^((Nat.clog 2 s + k)*s))
    (reading : k*s + (n+3) ≤ c*s) (cap : s*n^4 ≤ 2^n)
    (large : 128 ≤ Nat.clog 2 (Nat.clog 2 s)) :
    s * Nat.clog 2 s ≤ Nat.clog 2 (size mode n s) +
      (20 * Nat.clog 2 (Nat.clog 2 s) + (20+c))*s ∧
    Nat.clog 2 (size mode n s) ≤ s * Nat.clog 2 s + c*s := by
  obtain ⟨m,q,g,place,budget,loss⟩ :=
    ReaderScale.parameters hs (by omega) cap rfl rfl large
  obtain ⟨X,inst,v,cheap,sep,many⟩ := PhysicalCode.build place budget
  obtain ⟨a,b⟩ := rate mode hn hk bound reading cap v cheap sep
    ((10 * Nat.clog 2 (Nat.clog 2 s)+10)*s) (by omega)
  exact ⟨by nlinarith only [a], b⟩

theorem sharp (mode : Bool) (hn : 10 ≤ n) (lo : n + 3 ≤ s) (cap : s*n^4 ≤ 2^n)
    (large : 128 ≤ Nat.clog 2 (Nat.clog 2 s)) :
    s * Nat.clog 2 s ≤ Nat.clog 2 (size mode n s) +
      (20 * Nat.clog 2 (Nat.clog 2 s) + 30)*s ∧
    Nat.clog 2 (size mode n s) ≤ s * Nat.clog 2 s + 10*s := by
  apply sharpOf mode hn (by omega) (k := 9) (c := 10) (by decide) (count (by omega)) _ cap large
  omega

theorem sharpWide (mode : Bool) (hn : 10 ≤ n) (lo : n ≤ 2*s) (cap : s*n^4 ≤ 2^n)
    (large : 128 ≤ Nat.clog 2 (Nat.clog 2 s)) :
    s * Nat.clog 2 s ≤ Nat.clog 2 (size mode n s) +
      (20 * Nat.clog 2 (Nat.clog 2 s) + 35)*s ∧
    Nat.clog 2 (size mode n s) ≤ s * Nat.clog 2 s + 15*s := by
  apply sharpOf mode hn (by omega) (k := 12) (c := 15) (by decide) (countWide (by omega) lo) _ cap large
  omega

def threshold (r : ℕ) := max 10 (2^(2^(128+r)))

theorem precision (hn : threshold r ≤ n) (lo : n + 3 ≤ s) :
    10 ≤ n ∧ 128 ≤ Nat.clog 2 (Nat.clog 2 s) ∧
      r * (20 * Nat.clog 2 (Nat.clog 2 s) + 31) + 1 ≤ Nat.clog 2 s := by
  obtain ⟨ten,high⟩ := max_le_iff.mp hn
  have hs : 1 < s := by nlinarith
  have hpos := Nat.clog_pos (by decide : 1 < 2) hs
  let h := Nat.clog 2 s
  let d := Nat.clog 2 h
  have big : 128+r ≤ d := by
    have le : 2^(2^(128+r)) ≤ s := high.trans (by nlinarith)
    have a := Nat.clog_mono_right 2 le
    rw [Nat.clog_pow _ _ (by decide)] at a
    have b := Nat.clog_mono_right 2 a
    rw [Nat.clog_pow _ _ (by decide)] at b
    exact b
  have hd : 128 ≤ d := by omega
  refine ⟨ten,hd,?_⟩
  have hle : 2^d ≤ 2*h := ReaderScale.ceilBound h hpos
  have e : 2^70*(6*d+9)^2 ≤ 2*h := (ReaderScale.growth hd).trans hle
  change r*(20*d+31)+1 ≤ h
  have bound := Nat.mul_le_mul_right (20*d+31) (show r ≤ d by omega)
  nlinarith only [bound,e,Nat.zero_le d]

#print axioms Research.SharpReader.positive
#print axioms Research.SharpReader.sharpOf
#print axioms Research.SharpReader.sharp
#print axioms Research.SharpReader.sharpWide
#print axioms Research.SharpReader.precision
end Research.SharpReader
