import Mathlib.Data.Nat.Log
import Research.Circuits.FeatureInputs
import Research.Circuits.FeatureCode
import Research.Circuits.GroupedForm

namespace Research.PhysicalCode
open Research.B2 Research.LookupBank Research.BitStore Research.RowPacking
open Research.FeatureInputs Research.BilinearBias Fintype

def first (k : ℕ) := Nat.clog 2 k + 9
def second (k : ℕ) := first (first k)
def seed (k : ℕ) := width (first k) (second k)
def price (k : ℕ) := charge k (first k) (second k)
def total (m q g : ℕ) := price m + price (q*g) + q*2^g*g + m*q + 2*m

theorem room (k : ℕ) : 512*k ≤ 2^first k := by
  rw [first,pow_add,mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)

theorem features (k : ℕ) :
    ∃ u : Bits (seed k) → Fin k → F, Bias u ∧ Produced u (price k) :=
  generate (show 0 < first k by unfold first; omega)
    (show 0 < second k by unfold second first; omega) (room k) (room _)

variable {n s m q g : ℕ}

theorem build (place : seed (q*g) + seed m ≤ n) (cost : total m q g ≤ s) :
    ∃ X : Type, ∃ _ : Fintype X, ∃ v : X → Table n,
      (∀ x, MCSP (v x) s) ∧ HybridCover.Good v ∧
      m * (q*g) ≤ Nat.log 2 (card X) + 7*m + 128*(q*g) := by
  obtain ⟨pad,hn⟩ := Nat.exists_eq_add_of_le place
  rw [Nat.add_assoc] at hn
  subst n
  obtain ⟨u,hu,makeU⟩ := features m
  obtain ⟨v,hv,makeV⟩ := features (q*g)
  let E := (FeatureInputs.split (seed (q*g)) (seed m + pad)).trans
    (Equiv.prodCongr (Equiv.refl _) (FeatureInputs.split (seed m) pad))
  let N := seed (q*g) + (seed m + pad)
  obtain ⟨S,sep,many⟩ := pack (Fin m) (Fin (q*g))
  let U := fun x : Bits N => u (E x).2.1
  let V := fun x : Bits N => v (E x).1
  refine ⟨↥S,inferInstance,(fun a => FeatureCode.word U V a.val),?_,
    FeatureCode.good E u v hu hv S sep,by simpa only [card_fin] using many⟩
  have raw := start N
  obtain ⟨A,subA,hA,bankU⟩ := makeU raw (fun x => (E x).2.1)
    (fun i => ⟨(i.castAdd pad).natAdd (seed (q*g)),rfl⟩)
  obtain ⟨B,subB,hB,bankV⟩ := makeV hA (fun x => (E x).1)
    (fun j => subA ⟨j.castAdd (seed m + pad),rfl⟩)
  rw [Nat.zero_add] at hB
  intro a
  have cheap : MCSP (FeatureCode.word U V a.val) (total m q g) :=
    GroupedForm.physical hB a.val U V (fun i => subB (bankU i)) bankV
  obtain ⟨c,hc,le⟩ := cheap
  exact ⟨c,hc,le.trans cost⟩

#print axioms Research.PhysicalCode.room
#print axioms Research.PhysicalCode.features
#print axioms Research.PhysicalCode.build
end Research.PhysicalCode
