import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Research.Crossing

open Fintype

variable {X T A B : Type}

/-- Count all ordered pairs agreeing on the transcript, provided their
hybrids are distinguishable by two readout maps on accepted words. -/
theorem pairs [Fintype X] [Fintype T] [Fintype A]
    (code : X → T) (left right : A → X)
    (mix : ∀ x y, code x = code y → ∃ a, left a = x ∧ right a = y) :
    card X ^ 2 ≤ card T * card A := by
  classical
  let F := fun t => {x // code x = t}
  let P := Σ t, F t × F t
  have existsPair (p : P) : ∃ a, left a = p.2.1.val ∧ right a = p.2.2.val :=
    mix _ _ (p.2.1.property.trans p.2.2.property.symm)
  choose f hf using existsPair
  have inj : Function.Injective f := by
    rintro ⟨t,⟨x,hx⟩,⟨y,hy⟩⟩ ⟨u,⟨z,hz⟩,⟨w,hw⟩⟩ eq
    have h1 := hf ⟨t,⟨x,hx⟩,⟨y,hy⟩⟩
    have h2 := hf ⟨u,⟨z,hz⟩,⟨w,hw⟩⟩
    have ex : x = z := h1.1.symm.trans ((congrArg left eq).trans h2.1)
    have ey : y = w := h1.2.symm.trans ((congrArg right eq).trans h2.2)
    subst z
    subst w
    have et : t = u := hx.symm.trans hz
    cases et
    rfl
  have bound : (∑ t, card (F t) ^ 2) ≤ card A := by
    simpa only [P,card_sigma,card_prod,pow_two] using card_le_of_injective f inj
  have sum : (∑ t, card (F t)) = card X := by
    rw [← card_sigma]
    exact card_congr (Equiv.sigmaFiberEquiv code)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : T => 1 : T → ℕ)
    (fun t => card (F t))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,sum] at cs
  exact cs.trans (Nat.mul_le_mul_left _ bound)

/-- Shared background, two copies of the remaining bits, and a transcript
whose class permits independent choices on the two copies. -/
theorem crossing [Fintype B] [Fintype X] [Fintype T]
    (accept : B → X → X → Prop) [DecidablePred (fun z : B × X × X => accept z.1 z.2.1 z.2.2)]
    (code : B → X → T)
    (red blue : B → T → X → Prop)
    (witness : ∀ b x, red b (code b x) x ∧ blue b (code b x) x)
    (join : ∀ b t x y, red b t x → blue b t y → accept b x y) :
    (card B * card X) ^ 2 ≤ (card B * card T) *
      card {z : B × X × X // accept z.1 z.2.1 z.2.2} := by
  rw [← card_prod, ← card_prod]
  apply pairs (fun p => (p.1, code p.1 p.2))
    (fun a => (a.val.1,a.val.2.1)) (fun a => (a.val.1,a.val.2.2))
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  change (b,code b x) = (c,code c y) at h
  obtain ⟨rfl,e⟩ := Prod.mk.inj h
  have hy := (witness b y).2
  rw [← e] at hy
  exact ⟨⟨(b,x,y),join b _ _ _ (witness b x).1 hy⟩,rfl,rfl⟩

/-- The cut used to read the second list is determined by the first
candidate. The two lists need not use a common partition of coordinates. -/
theorem local_lists [Fintype X] [Fintype T] [Fintype A]
    (code : X → T) (l k : ℕ)
    (near : A → Fin l → X) (other : A → T → Bool → Fin k → X)
    (mix : ∀ x y, code x = code y → ∃ a i j,
      (near a i = x ∧ other a (code x) false j = y) ∨
      (near a i = y ∧ other a (code y) true j = x)) :
    card X ^ 2 ≤ card T * (card A * (2 * (l * k))) := by
  let out (p : A × Bool × Fin l × Fin k) :=
    other p.1 (code (near p.1 p.2.2.1)) p.2.1 p.2.2.2
  let left := fun p : A × Bool × Fin l × Fin k =>
    if p.2.1 then out p else near p.1 p.2.2.1
  let right := fun p : A × Bool × Fin l × Fin k =>
    if p.2.1 then near p.1 p.2.2.1 else out p
  have hit : ∀ x y, code x = code y → ∃ p, left p = x ∧ right p = y := by
    intro x y eq
    obtain ⟨a,i,j,h⟩ := mix x y eq
    rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact ⟨(a,false,i,j),hx,by simpa [right,out,hx] using hy⟩
    · exact ⟨(a,true,i,j),by simpa [left,out,hy] using hx,hy⟩
  simpa only [card_prod,card_bool,card_fin] using pairs code left right hit

open Finset

/-- A list of sign vectors with high correlation to a masked word is
small if distinct vectors have low correlation to each other. -/
theorem list_energy {I : Type} [Fintype I] [Fintype X]
    (v : X → I → ℤ) (w : I → ℤ) (a b d : ℤ)
    (pos : 0 ≤ a) (mass : ∑ i, w i ^ 2 ≤ d)
    (hit : ∀ x, a ≤ ∑ i, w i * v x i)
    (diag : ∀ x, ∑ i, v x i * v x i ≤ d + b)
    (sep : ∀ x y, x ≠ y → ∑ i, v x i * v y i ≤ b) :
    ((card X : ℤ) * a)^2 ≤ d * ((card X : ℤ) * (d + card X * b)) := by
  classical
    let u := fun i => ∑ x, v x i
    have lo : (card X : ℤ) * a ≤ ∑ i, w i * u i := by
      simp only [u, mul_sum]
      rw [sum_comm]
      simpa using sum_le_sum (s := univ) (fun x _ => hit x)
    have row (x : X) : ∑ y, ∑ i, v x i * v y i ≤ d + card X * b := by
      calc
        _ ≤ ∑ y, ((if x = y then d else 0) + b) := by
          apply sum_le_sum
          intro y _
          by_cases h : x = y
          · subst y; simpa using diag x
          · simpa [h] using sep x y h
        _ = _ := by simp [sum_add_distrib]
    have hi : ∑ i, u i ^ 2 ≤ (card X : ℤ) * (d + card X * b) := by
      simp only [u, sq, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      simpa only [sum_const,card_univ,nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun x _ => (sum_comm (s := univ) (t := univ)
          (f := fun i y => v x i * v y i)).trans_le (row x))
    have nonneg : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
    exact (pow_le_pow_left₀ (mul_nonneg (Int.natCast_nonneg _) pos) lo 2).trans
      ((sum_mul_sq_le_sq_mul_sq univ w u).trans
        (mul_le_mul mass hi (sum_nonneg fun _ _ => sq_nonneg _) (nonneg.trans mass)))

end Research.Crossing

#print axioms Research.Crossing.pairs
#print axioms Research.Crossing.crossing
#print axioms Research.Crossing.local_lists
#print axioms Research.Crossing.list_energy
