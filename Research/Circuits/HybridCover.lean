import Research.Circuits.HybridList

namespace Research.HybridCover
open Fintype Finset
variable {I X A T : Type} [Fintype I] [Fintype X] [Fintype A] [Fintype T]

def mask (p z : I → Bool) (b : Bool) (i : I) : ℤ :=
  if p i = b then sign (z i) else 0

theorem bound (d : 0 < (card I : ℤ)) (v : X → I → Bool) (sep : Good v)
    (a : A → I → Bool) (code : X → T) (cut : T → I → Bool)
    (bal : ∀ t b, card I ≤ 4 * (univ.filter fun i => cut t i = b).card)
    (mix : ∀ x y, code x = code y → ∃ z, ∀ i,
      a z i = if cut (code x) i then v x i else v y i) :
    card X ^ 2 ≤ card T * (card A * 882) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => simp
  | inr h =>
    have full (z : A) := shortList d v sep (fun i => sign (a z i))
      (by intro i; cases a z i <;> decide)
    choose near hn using full
    have part (z : A) (t : T) (b : Bool) := shortList d v sep (mask (cut t) (a z) b)
      (by intro i; unfold mask; split <;> cases a z i <;> decide)
    choose other ho using part
    apply Crossing.local_lists code 21 21 near other
    intro x y eq
    obtain ⟨z,hz⟩ := mix x y eq
    have side (u : X) (b : Bool) (hu : ∀ i, cut (code x) i = b → a z i = v u i) :
        ∃ j, other z (code x) b j = u := by
      apply ho
      have e (i : I) : mask (cut (code x)) (a z) b i * sign (v u i) =
          if cut (code x) i = b then (64 : ℤ) else 0 := by
        unfold mask
        split
        · rename_i he
          rw [hu i he]
          cases v u i <;> decide
        · simp
      simp only [e, ← sum_filter, sum_const, nsmul_eq_mul]
      have hb := bal (code x) b
      omega
    have close : 16 * (card I : ℤ) ≤ dot (a z) (v x) ∨
        16 * (card I : ℤ) ≤ dot (a z) (v y) := by
      have e : dot (a z) (v x) + dot (a z) (v y) =
          64 * (card I : ℤ) + dot (v x) (v y) := by
        unfold dot
        rw [← sum_add_distrib, show 64 * (card I : ℤ) = ∑ _i : I, (64 : ℤ) by simp [mul_comm],
          ← sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hz]
        cases cut (code x) i <;> cases v x i <;> cases v y i <;> decide
      by_cases he : x = y
      · subst y
        have hpos : 0 ≤ dot (v x) (v x) := sum_nonneg fun i _ => mul_self_nonneg _
        omega
      · have hl := (sep x y he).1
        omega
    rcases close with hx | hy
    · obtain ⟨i,hi⟩ := hn z x hx
      obtain ⟨j,hj⟩ := side y false (by intro i h; simp [hz, h])
      exact ⟨z,i,j,Or.inl ⟨hi,hj⟩⟩
    · obtain ⟨i,hi⟩ := hn z y hy
      obtain ⟨j,hj⟩ := side x true (by intro i h; simp [hz, h])
      rw [eq] at hj
      exact ⟨z,i,j,Or.inr ⟨hi,hj⟩⟩

#print axioms bound
end Research.HybridCover
