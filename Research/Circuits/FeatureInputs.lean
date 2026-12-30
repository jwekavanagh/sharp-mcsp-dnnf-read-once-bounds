import Research.Circuits.FieldStore
import Research.Circuits.PowerFeatures
import Mathlib.FieldTheory.Finite.GaloisField

namespace Research.FeatureInputs
open Research.B2 Research.LookupBank Research.BitStore Research.BilinearBias
open Research.PowerFeatures Fintype

variable {b c k n t r : ℕ}

def split (b c : ℕ) : Bits (b+c) ≃ Bits b × Bits c where
  toFun x := (fun i => x (i.castAdd c),fun j => x (j.natAdd b))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    refine funext (Fin.addCases (fun i => ?_) (fun j => ?_))
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv p := Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))

def bits (b : ℕ) : Bits b ≃ (Fin b → F) where
  toFun x i := input (x i)
  invFun z i := output (z i)
  left_inv x := funext fun i => encode (x i)
  right_inv z := funext fun i => decode (z i)

theorem field (b : ℕ) (hb : 0 < b) :
    ∃ K : Type, ∃ _ : Field K, ∃ _ : Algebra F K, ∃ _ : Fintype K,
      card K = 2^b ∧ Nonempty (K ≃ₗ[F] (Fin b → F)) := by
  let K := GaloisField 2 b
  let _ : Fintype K := Fintype.ofFinite K
  let B := Module.finBasisOfFinrankEq (ZMod 2) K (GaloisField.finrank 2 hb.ne')
  refine ⟨K, inferInstance, inferInstance, inferInstance, ?_, ⟨B.equivFun⟩⟩
  rw [Fintype.card_eq_nat_card]
  exact GaloisField.card 2 b hb.ne'

def Produced (u : Bits r → Fin k → F) (cost : ℕ) :=
  ∀ {n t : ℕ} {A : Set (Table n)}, Store A t →
    ∀ p : Bits n → Bits r, (∀ i, (fun x => p x i) ∈ A) →
      ∃ B, A ⊆ B ∧ Store B (t+cost) ∧ ∀ i, wire (fun x => u (p x) i) ∈ B

abbrev width (b c : ℕ) := b + (c+c)
def charge (k b c : ℕ) := FieldStore.cost b c + FieldStore.cost k b

theorem generate (hb : 0 < b) (hc : 0 < c) (big : 512*k ≤ 2^b)
    (inner : 512*b ≤ 2^c) :
    ∃ u : Bits (width b c) → Fin k → F, Bias u ∧ Produced u (charge k b c) := by
  obtain ⟨K,fK,aK,tK,kcard,⟨e⟩⟩ := field b hb
  obtain ⟨L,fL,aL,tL,lcard,⟨f⟩⟩ := field c hc
  let z := (bits b).trans e.symm.toEquiv
  let y := (bits c).trans f.symm.toEquiv
  let d := (split c c).trans (Equiv.prodCongr y (bits c))
  let E := (split b (c+c)).trans (Equiv.prodCongr z d)
  let v := lift f (fun x : Fin c → F => x) b
  let u := lift e v k
  have bias : Bias u := twice e f (kcard.symm ▸ big) (lcard.symm ▸ inner)
  refine ⟨fun x => u (E x),?_,?_⟩
  · intro a ha
    rw [Equiv.sum_comp E (fun s => chi (dot a (u s))),card_congr E]
    exact bias a ha
  intro n t A h p raw
  let s := fun x => E (p x)
  have hz : FieldStore.Ready A e (fun x => (s x).1) := by
    intro i
    have eq : wire (fun x => e (s x).1 i) = fun x => p x (i.castAdd (c+c)) := by
      funext x
      change output (e (e.symm _) i) = _
      rw [e.apply_symm_apply]
      exact encode _
    rw [eq]
    exact raw _
  have hy : FieldStore.Ready A f (fun x => (s x).2.1) := by
    intro i
    have eq : wire (fun x => f (s x).2.1 i) = fun x => p x ((i.castAdd c).natAdd b) := by
      funext x
      change output (f (f.symm _) i) = _
      rw [f.apply_symm_apply]
      exact encode _
    rw [eq]
    exact raw _
  have hw (i : Fin c) : wire (fun x => (s x).2.2 i) ∈ A := by
    have eq : wire (fun x => (s x).2.2 i) = fun x => p x ((i.natAdd c).natAdd b) :=
      funext fun x => encode _
    rw [eq]
    exact raw _
  obtain ⟨B,sub,hB,hv⟩ := FieldStore.build h f _ hy (fun x => (s x).2.2) hw b
  obtain ⟨C,sub',hC,hu⟩ := FieldStore.build hB e (fun x => (s x).1)
    (fun i => sub (hz i)) (fun x => v (s x).2) hv k
  rw [Nat.add_assoc] at hC
  exact ⟨C,sub.trans sub',hC,hu⟩

#print axioms Research.FeatureInputs.field
#print axioms Research.FeatureInputs.generate
end Research.FeatureInputs
