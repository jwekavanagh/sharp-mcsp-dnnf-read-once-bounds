import Research.Circuits.HybridCover
import Research.Circuits.SupportDescent
import Mathlib.Data.Fintype.Pi

namespace Research.AdaptiveBound
open Research.SupportDescent Research.HybridCover Fintype Finset
open scoped Classical
variable {I G X : Type} [Fintype I] [Fintype G] [Fintype X]

noncomputable def counting (big : 8 ≤ card I) : Measure I where
  D := card I
  size u := (univ.filter u).card
  large := big
  empty u hu := by simp [hu]
  single u j h := by
    apply Finset.card_le_one.mpr
    intro i hi k hk
    exact ((h i).mp (mem_filter.mp hi).2).trans ((h k).mp (mem_filter.mp hk).2).symm
  cover u a b h := by
    apply le_trans _ (Finset.card_union_le (univ.filter a) (univ.filter b))
    apply Finset.card_le_card
    intro i hi
    simpa using h i (mem_filter.mp hi).2
  compl u := by
    rw [← Finset.card_univ]
    have e := card_filter_add_card_filter_not (s := univ) u
    refine Eq.trans ?_ e
    congr 3

noncomputable def accepted (C : Graph I G) : Finset (Word I) :=
  univ.filter (C.holds C.root)

omit [Fintype G] in
theorem certificates (C : Graph I G) (big : 8 ≤ card I)
    (small : (accepted C).card ≤ 2^(card I / 4)) : Sparse C (counting big) := by
  intro x u cert
  obtain ⟨f,hf⟩ := completions u cert
  have le := Fintype.card_le_of_injective f (fun {_ _} => hf _ _)
  simp only [Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype] at le
  have h : 2^(univ.filter (fun i => ¬ u i)).card ≤ (2:ℕ)^(card I / 4) :=
    le.trans small
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
  change 3*card I ≤ 4*(univ.filter u).card
  have hc' := card_filter_add_card_filter_not (s := univ) u
  rw [Finset.card_univ] at hc'
  omega

theorem lower {p t : Bool} (C : Graph I G) (ok : ∀ g, Step C p t g)
    (big : 8 ≤ card I) (small : (accepted C).card ≤ 2^(card I / 4))
    (v : X → Word I) (sep : Good v) (yes : ∀ x, C.holds C.root (v x)) :
    card X ^ 2 ≤ card G * ((accepted C).card * 882) := by
  let T := {g // Balanced (counting big) (C.supp g)}
  obtain ⟨code,mix⟩ := SupportDescent.cover ok (certificates C big small) v yes
  let cut (g : T) (i : I) := decide (C.supp g.val i)
  have bal (g : T) (b : Bool) : card I ≤ 4*(univ.filter (fun i => cut g i = b)).card := by
    obtain ⟨h₁,h₂⟩ := g.property
    cases b
    · simp only [cut, decide_eq_false_iff_not]
      refine h₂.trans (le_of_eq ?_)
      dsimp [counting]
      congr 4
    · simpa [cut, counting] using h₁
  have h := HybridCover.bound (by omega) v sep (fun z : ↥(accepted C) => z.val) code cut bal
  have key : card X ^ 2 ≤ card T * (card ↥(accepted C) * 882) := by
    apply h
    intro x y eq
    let z : Word I := fun i => if cut (code x) i then v x i else v y i
    have hz : C.holds C.root z := by
      apply mix x y eq
      · intro i hi; simp [z, cut, hi]
      · intro i hi; simp [z, cut, hi]
    exact ⟨⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩,fun _ => rfl⟩
  rw [Fintype.card_coe] at key
  exact key.trans (Nat.mul_le_mul_right _
    (Fintype.card_le_of_injective (fun a : T => a.val) Subtype.val_injective))

#print axioms Research.AdaptiveBound.certificates
#print axioms Research.AdaptiveBound.lower
end Research.AdaptiveBound
