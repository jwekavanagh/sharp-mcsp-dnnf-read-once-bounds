import Research.Circuits.PhysicalCode
import Mathlib.Tactic.Positivity

namespace Research.ReaderScale
open Research.PhysicalCode

variable {n s h d m l g : ℕ}

theorem ceilBound (x : ℕ) (hx : 0 < x) : 2 ^ Nat.clog 2 x ≤ 2*x := by
  by_cases small : x ≤ 1
  · rw [Nat.clog_of_right_le_one small]; simp; omega
  have a := Nat.pow_pred_clog_lt_self 2 (show 1 < x by omega)
  have b := Nat.clog_pos (by decide : 1 < 2) (show 1 < x by omega)
  calc
    _ = 2 * 2^(Nat.clog 2 x - 1) := by rw [← pow_succ',Nat.sub_add_cancel b]
    _ ≤ 2*x := Nat.mul_le_mul_left 2 a.le

theorem growth (hd : 128 ≤ d) : 2^70*(6*d+9)^2 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ 2 d]
    have step : (6*(d+1)+9)^2 ≤ 2*(6*d+9)^2 := by nlinarith
    exact (Nat.mul_le_mul_left _ step).trans (by nlinarith only [ih])

theorem scales (hs : 1 < s) (eh : h = Nat.clog 2 s) (ed : d = Nat.clog 2 h)
    (hd : 128 ≤ d) : 12*d+32 ≤ h ∧ h^12 ≤ s := by
  have hp : 0 < h := eh.symm ▸ Nat.clog_pos (by decide : 1 < 2) hs
  have twice : 2^d ≤ 2*h := ed.symm ▸ ceilBound h hp
  have large : 12*d+32 ≤ h := by
    have := growth hd
    nlinarith
  refine ⟨large,?_⟩
  have hle : h ≤ 2^d := ed.symm ▸ Nat.le_pow_clog (by decide) _
  calc
    h^12 ≤ (2^d)^12 := Nat.pow_le_pow_left hle _
    _ = 2^(d*12) := (pow_mul _ _ _).symm
    _ ≤ 2^(h-1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ s := by rw [eh]; exact (Nat.pow_pred_clog_lt_self 2 hs).le

theorem slack (hs : 1 < s) (cap : s*n^4 ≤ 2^n) (hn : 0 < n)
    (eh : h = Nat.clog 2 s) (ed : d = Nat.clog 2 h) :
    h + 4*d ≤ n+5 := by
  have lt : h ≤ n := by
    rw [eh]
    exact Nat.clog_le_of_le_pow ((Nat.le_mul_of_pos_right _ (by positivity : 0 < n^4)).trans cap)
  have hpos := Nat.clog_pos (by decide : 1 < 2) hs
  have a : 2^h ≤ 2*s := by rw [eh]; exact ceilBound s (by omega)
  have b : 2^d ≤ 2*n := by rw [ed]; exact (ceilBound h (by omega)).trans (by omega)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [pow_add, mul_comm 4, pow_mul, pow_add]
  refine (Nat.mul_le_mul a (Nat.pow_le_pow_left b 4)).trans ?_
  rw [mul_pow]
  nlinarith only [cap]

theorem firstBank (eh : h = Nat.clog 2 s) (ed : d = Nat.clog 2 h)
    (hp : 1 ≤ h) (hd : 128 ≤ d) (large : 12*d+32 ≤ h) (fit : m*h^5 ≤ s) :
    first m + 5*d ≤ h+15 := by
  by_cases z : m = 0
  · subst m; simp [first]; omega
  have a : 2^d ≤ 2*h := ed.symm ▸ ceilBound h hp
  have b : s ≤ 2^h := eh.symm ▸ Nat.le_pow_clog (by decide) _
  have ub : Nat.clog 2 m + 5*d ≤ h+6 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [pow_add,mul_comm 5,pow_mul,pow_add]
    refine (Nat.mul_le_mul (ceilBound m (by omega)) (Nat.pow_le_pow_left a 5)).trans ?_
    rw [mul_pow]
    nlinarith only [fit.trans b]
  unfold first
  omega

theorem smallBank (ed : d = Nat.clog 2 h) (hd : 128 ≤ d) (fit : l ≤ h^6) :
    first l ≤ 6*d+9 ∧ 2*second l + 50 ≤ d := by
  have a : h ≤ 2^d := ed.symm ▸ Nat.le_pow_clog (by decide) _
  have b : first l ≤ 6*d+9 := by
    have hl := fit.trans (Nat.pow_le_pow_left a 6)
    rw [← pow_mul] at hl
    have := Nat.clog_le_of_le_pow hl
    unfold first
    omega
  have step : 2*Nat.clog 2 (first l) + 68 ≤ d := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [pow_add,mul_comm 2,pow_mul]
    have le : 2^Nat.clog 2 (first l) ≤ 2*(6*d+9) :=
      (ceilBound _ (by unfold first; omega)).trans (Nat.mul_le_mul_left _ b)
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le 2)).trans ?_
    exact le_trans (by ring_nf; exact le_rfl) (growth hd)
  exact ⟨b,show 2*(Nat.clog 2 (first l)+9)+50 ≤ d by omega⟩

theorem space (eh : h = Nat.clog 2 s) (ed : d = Nat.clog 2 h)
    (hd : 128 ≤ d) (large : 12*d+32 ≤ h) (avail : h+4*d ≤ n+5)
    (fit : m*h^5 ≤ s) (short : l ≤ h^6) :
    seed l + seed m ≤ n ∧ first m ≤ h ∧ second m ≤ h ∧ first l ≤ h ∧ second l ≤ h := by
  have a := firstBank eh ed (by omega) hd large fit
  have b := smallBank ed hd short
  have c : second m ≤ d+9 := Nat.add_le_add_right
    ((Nat.clog_mono_right 2 (show first m ≤ h by omega)).trans_eq ed.symm) _
  unfold seed FeatureInputs.width
  omega

theorem chargeBound {k : ℕ} (hp : 1 ≤ h) (hb : first k ≤ h) (hc : second k ≤ h) :
    price k ≤ 4*h^4 + 4*k*h^3 := by
  have base {r : ℕ} (le : r ≤ h) : 2*r^3 + 2*r ≤ 4*h^3 := by
    have hi : h ≤ h^3 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
    have := Nat.pow_le_pow_left le 3
    omega
  unfold price FeatureInputs.charge FieldStore.cost
  rw [← Nat.mul_add,← Nat.mul_add k]
  exact Nat.add_le_add ((Nat.mul_le_mul hb (base hc)).trans (by ring_nf; exact le_rfl))
    ((Nat.mul_le_mul_left _ (base hb)).trans (by ring_nf; exact le_rfl))

theorem tableCost (eh : h = Nat.clog 2 s) (ed : d = Nat.clog 2 h)
    (hs : 1 < s) (hp : 1 ≤ h) (eg : g + 10*d = h) :
    (h^5*2^g*g) * h^2 ≤ 2*s := by
  have a : h ≤ 2^d := ed.symm ▸ Nat.le_pow_clog (by decide) _
  have b : 2^h ≤ 2*s := eh.symm ▸ ceilBound s (by omega)
  calc
    _ ≤ (h^5*2^g*h) * h^2 := by gcongr; omega
    _ = 2^g*h^8 := by ring
    _ ≤ 2^g*h^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
    _ ≤ 2^g*(2^d)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)
    _ = 2^h := by rw [← pow_mul,← pow_add,mul_comm d,eg]
    _ ≤ _ := b

theorem budget (large : 128 ≤ h) (huge : h^12 ≤ s)
    (fit : m*h^5 ≤ s-s/h) (short : h^5*g ≤ h^6)
    (table : (h^5*2^g*g)*h^2 ≤ 2*s)
    (sizes : first m ≤ h ∧ second m ≤ h ∧ first (h^5*g) ≤ h ∧ second (h^5*g) ≤ h) :
    total m (h^5) g ≤ s := by
  have hp : 1 ≤ h := by omega
  have a := chargeBound hp sizes.1 sizes.2.1
  have b := chargeBound hp sizes.2.2.1 sizes.2.2.2
  have tiny (k : ℕ) (hk : k ≤ 12) : h^k ≤ s :=
    (Nat.pow_le_pow_right hp hk).trans huge
  have mBound : m*h^5 ≤ s := fit.trans (Nat.sub_le _ _)
  have p₁ : price m * h^2 ≤ 8*s := by
    nlinarith only [Nat.mul_le_mul_right (h^2) a,tiny 6 (by decide),mBound]
  have p₂ : price (h^5*g) * h^2 ≤ 8*s := by
    nlinarith only [Nat.mul_le_mul_right (h^2) b,tiny 6 (by decide),
      (Nat.mul_le_mul_right (h^5) short),tiny 11 (by decide)]
  have p₃ : 2*m*h^2 ≤ 2*s := by
    have hh := (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp (by decide : 2 ≤ 5))).trans mBound
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hh
  let extra := price m + price (h^5*g) + h^5*2^g*g + 2*m
  have all : extra * h^2 ≤ 20*s := by
    unfold extra
    simp only [add_mul]
    omega
  have enough : extra ≤ s/h := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    refine Nat.le_of_mul_le_mul_right ?_ hp
    rw [mul_assoc,← sq]
    exact all.trans (by rw [mul_comm s]; exact Nat.mul_le_mul_right _ (by omega))
  have := Nat.div_le_self s h
  unfold extra at enough
  unfold total
  omega

theorem loss (hp : 128 ≤ h) (huge : h^12 ≤ s)
    (hi : m*h^5 ≤ s) (lo : s-s/h < (m+1)*h^5) (eg : g + 10*d = h) :
    s*h + 7*m + 128*(h^5*g) ≤ m*(h^5*g) + (10*d+10)*s := by
  have one : 1 ≤ h := by omega
  have short : h^5*g ≤ h^6 := by rw [show h^6 = h^5*h by ring]; gcongr; omega
  have am : m ≤ s := (Nat.le_mul_of_pos_right _ (by positivity : 0 < h^5)).trans hi
  have tiny := (Nat.pow_le_pow_right one (by decide : 7 ≤ 12)).trans huge
  have al : 128*(h^5*g) ≤ s := (Nat.mul_le_mul hp short).trans (by
    rw [show h*h^6 = h^7 by ring]; exact tiny)
  have sc : s ≤ m*h^5 + s/h + h^5 := by rw [add_mul,one_mul] at lo; omega
  have gap : s*g ≤ m*(h^5*g) + 2*s := by
    have a := Nat.mul_le_mul_right g sc
    have b := (Nat.mul_le_mul_left (s/h) (show g ≤ h by omega)).trans (Nat.div_mul_le_self s h)
    nlinarith only [a,b,short,(Nat.pow_le_pow_right one (by decide : 6 ≤ 12)).trans huge]
  nlinarith only [congrArg (fun z => s*z) eg, gap,am,al]

theorem parameters (hs : 1 < s) (hn : 0 < n) (cap : s*n^4 ≤ 2^n)
    (eh : h = Nat.clog 2 s) (ed : d = Nat.clog 2 h) (hd : 128 ≤ d) :
    ∃ m q g : ℕ, seed (q*g) + seed m ≤ n ∧ total m q g ≤ s ∧
      s*h + 7*m + 128*(q*g) ≤ m*(q*g) + (10*d+10)*s := by
  obtain ⟨large,huge⟩ := scales hs eh ed hd
  have hp : 128 ≤ h := by omega
  let g := h - 10*d
  let m := (s-s/h)/h^5
  have eg : g + 10*d = h := by unfold g; omega
  have a : m*h^5 ≤ s-s/h := Nat.div_mul_le_self _ _
  have b : m*h^5 ≤ s := a.trans (Nat.sub_le _ _)
  have c : s-s/h < (m+1)*h^5 := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (by positivity)
  have short : h^5*g ≤ h^6 := by rw [show h^6 = h^5*h by ring]; gcongr; omega
  obtain ⟨addr,sz⟩ := space eh ed hd large (slack hs cap hn eh ed) b short
  exact ⟨m,h^5,g,addr,budget hp huge a short (tableCost eh ed hs (by omega) eg) sz,
    loss hp huge b c eg⟩

#print axioms Research.ReaderScale.ceilBound
#print axioms Research.ReaderScale.growth
#print axioms Research.ReaderScale.scales
#print axioms Research.ReaderScale.slack
#print axioms Research.ReaderScale.firstBank
#print axioms Research.ReaderScale.smallBank
#print axioms Research.ReaderScale.space
#print axioms Research.ReaderScale.chargeBound
#print axioms Research.ReaderScale.tableCost
#print axioms Research.ReaderScale.budget
#print axioms Research.ReaderScale.loss
#print axioms Research.ReaderScale.parameters
end Research.ReaderScale
