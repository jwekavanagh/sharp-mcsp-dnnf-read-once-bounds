import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

namespace Research.RowPacking
open Fintype Finset
open scoped Classical

abbrev Bit := ZMod 2
abbrev Array2 (I J : Type) := I → J → Bit
abbrev Slot := Fin 128
variable {I J : Type}

/-- Instead of measuring rank we just exhibit 128 different rows. -/
def Spread (B : Array2 I J) := ∃ r : Slot → I, Function.Injective (fun k => B (r k))

theorem reverse {A B : Array2 I J} (h : Spread (A-B)) : Spread (B-A) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,fun a b e => hr ?_⟩
  rw [← neg_sub B A]
  exact congrArg Neg.neg e

abbrev Book (I J : Type) := (I → Slot) × Array2 Slot J
def read (t : Book I J) : Array2 I J := fun i => t.2 (t.1 i)

variable [Fintype I] [Fintype J]

theorem describe (B : Array2 I J) (h : ¬ Spread B) : ∃ t : Book I J, read t = B := by
  let R := univ.image B
  have mem (i : I) : B i ∈ R := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have le : card ↥R ≤ card Slot := by
    by_contra! lt
    obtain ⟨e⟩ : Nonempty (Slot ↪ ↥R) := Function.Embedding.nonempty_of_card_le lt.le
    have existsRow (k : Slot) : ∃ i, B i = (e k).val := by
      obtain ⟨i,_,hi⟩ := mem_image.mp (e k).property
      exact ⟨i,hi⟩
    choose r hr using existsRow
    apply h
    refine ⟨r,fun a b hab => e.injective (Subtype.ext ?_)⟩
    exact (hr a).symm.trans (hab.trans (hr b))
  obtain ⟨e⟩ : Nonempty (↥R ↪ Slot) := Function.Embedding.nonempty_of_card_le le
  refine ⟨(fun i => e ⟨B i,mem i⟩, Function.extend e Subtype.val (fun _ => 0)), ?_⟩
  funext i
  exact e.injective.extend_apply Subtype.val (fun _ => 0) ⟨B i,mem i⟩

def Separated (S : Finset (Array2 I J)) :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Spread (A-B)

theorem net (I J : Type) [Fintype I] [Fintype J] :
    ∃ S : Finset (Array2 I J), Separated S ∧
      ∀ A : Array2 I J, ∃ B ∈ S, ¬ Spread (A-B) := by
  let allSets := (univ : Finset (Array2 I J)).powerset.filter Separated
  have ne : allSets.Nonempty := ⟨∅,by simp [allSets,Separated]⟩
  obtain ⟨S,hs,best⟩ := Finset.exists_max_image allSets Finset.card ne
  have sep := (mem_filter.mp hs).2
  refine ⟨S,sep,?_⟩
  intro A
  by_contra! far
  have miss : A ∉ S := by
    intro ha
    obtain ⟨r,hr⟩ := far A ha
    rw [sub_self] at hr
    have e : (0 : Slot) = 1 := hr rfl
    exact (by decide : (0 : Slot) ≠ 1) e
  have add : Separated (insert A S) := by
    intro B hb C hc h
    rcases mem_insert.mp hb with he|hh <;> rcases mem_insert.mp hc with he'|hh'
    · exact (h (he.trans he'.symm)).elim
    · subst B; exact far C hh'
    · subst C; exact reverse (far B hh)
    · exact sep B hh C hh' h
  have := best (insert A S) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),add⟩)
  rw [card_insert_of_notMem miss] at this
  omega

theorem pack (I J : Type) [Fintype I] [Fintype J] :
    ∃ S : Finset (Array2 I J), Separated S ∧
      card I * card J ≤ Nat.log 2 (card ↥S) + 7*card I + 128*card J := by
  obtain ⟨S,sep,near⟩ := net I J
  refine ⟨S,sep,?_⟩
  let f : ↥S × Book I J → Array2 I J := fun p => p.1.val + read p.2
  have surj : Function.Surjective f := by
    intro A
    obtain ⟨B,hb,h⟩ := near A
    obtain ⟨t,ht⟩ := describe _ h
    exact ⟨(⟨B,hb⟩,t),show B + read t = A by rw [ht,add_comm,sub_add_cancel]⟩
  have le := card_le_of_surjective f surj
  have eq : card (Array2 I J) = 2^(card I * card J) := by
    rw [Nat.mul_comm, pow_mul]
    simp [Array2, Bit, ZMod.card]
  have cost : card (Book I J) = 2^(7*card I + 128*card J) := by
    rw [pow_add, pow_mul, mul_comm 128, pow_mul]
    simp [Book,Array2,Slot,Bit,ZMod.card]
  rw [eq,card_prod,cost] at le
  have lt := lt_of_le_of_lt le (Nat.mul_lt_mul_of_pos_right
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (card ↥S)) (Nat.two_pow_pos _))
  rw [← pow_add] at lt
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp lt
  omega

#print axioms Research.RowPacking.reverse
#print axioms Research.RowPacking.describe
#print axioms Research.RowPacking.net
#print axioms Research.RowPacking.pack
end Research.RowPacking
