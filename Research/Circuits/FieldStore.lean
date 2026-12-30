import Research.Circuits.BitStore
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Research.FieldStore
open Research.B2 Research.LookupBank Research.BitStore Fintype Finset
open scoped Classical

variable {n b t : ℕ} {A : Set (Table n)} {K : Type} [Field K] [Algebra F K]

def basis (e : K ≃ₗ[F] (Fin b → F)) (i : Fin b) := e.symm (fun j => if i = j then 1 else 0)

theorem expand (e : K ≃ₗ[F] (Fin b → F)) (x : K) :
    x = ∑ i, e x i • basis e i := by
  apply e.injective
  ext j
  simp [map_sum,map_smul,basis,Finset.sum_apply,Pi.smul_apply]

theorem tensor (e : K ≃ₗ[F] (Fin b → F)) (x y : K) (l : Fin b) :
    e (x*y) l = ∑ ij : Fin b × Fin b, e (basis e ij.1 * basis e ij.2) l *
      (e x ij.1 * e y ij.2) := by
  conv_lhs => rw [expand e x, expand e y]
  rw [Fintype.sum_prod_type]
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def Ready (A : Set (Table n)) (e : K ≃ₗ[F] (Fin b → F)) (z : Bits n → K) :=
  ∀ i, wire (fun x => e (z x) i) ∈ A

theorem multiply (h : Store A t) (e : K ≃ₗ[F] (Fin b → F))
    (z w : Bits n → K) (hz : Ready A e z) (hw : Ready A e w) :
    ∃ B, A ⊆ B ∧ Store B (t+2*b^3) ∧ Ready B e (fun x => z x * w x) := by
  let r (l : Fin b) (x : Bits n) := e (z x * w x) l
  refine ⟨bank r ∪ A,Set.subset_union_right,?_,fun i => .inl (available r i)⟩
  rw [show 2*b^3 = card (Fin b) * (2*card (Fin b × Fin b)) by simp; ring]
  apply bulk h r
  intro l B j sub hj
  let c (ij : Fin b × Fin b) := e (basis e ij.1 * basis e ij.2) l
  let f (ij : Fin b × Fin b) (x : Bits n) := e (z x) ij.1
  let g (ij : Fin b × Fin b) (x : Bits n) := e (w x) ij.2
  have eq : r l = fun x => ∑ ij, c ij * (f ij x * g ij x) := funext fun x =>
    tensor e (z x) (w x) l
  rw [eq]
  exact products hj c f g (fun ij => sub (hz ij.1)) (fun ij => sub (hw ij.2))

theorem powers (h : Store A t) (e : K ≃ₗ[F] (Fin b → F))
    (z : Bits n → K) (hz : Ready A e z) (k : ℕ) :
    ∃ B, A ⊆ B ∧ Store B (t+k*(2*b^3)) ∧
      ∀ j : ℕ, j ≤ k → Ready B e (fun x => z x ^ j) := by
  induction k with
  | zero =>
    let r (i : Fin b) (_ : Bits n) := e 1 i
    refine ⟨bank r ∪ A,Set.subset_union_right,?_,?_⟩
    · have emit := bulk h r 0 (fun i _ _ _ hj => hj.constant (output (e 1 i)))
      simpa using emit
    · intro j hj i
      have eq : j = 0 := by omega
      simp only [eq,pow_zero]
      exact .inl (available r i)
  | succ k ih =>
    obtain ⟨B,sub,hB,all⟩ := ih
    obtain ⟨C,sub',hC,last⟩ := multiply hB e _ z (all k le_rfl) (fun i => sub (hz i))
    refine ⟨C,sub.trans sub',?_,?_⟩
    · rw [Nat.succ_mul,← Nat.add_assoc]
      exact hC
    · intro j hj i
      by_cases eq : j = k+1
      · subst j; simp only [pow_succ]; exact last i
      exact sub' (all j (by omega) i)

def feature (e : K ≃ₗ[F] (Fin b → F)) (z : Bits n → K)
    (u : Bits n → Fin b → F) (k : ℕ) (x : Bits n) (j : Fin k) :=
  ∑ i, e (z x ^ j.val) i * u x i

def cost (k b : ℕ) := k*(2*b^3) + k*(2*b)

theorem build (h : Store A t) (e : K ≃ₗ[F] (Fin b → F))
    (z : Bits n → K) (hz : Ready A e z) (u : Bits n → Fin b → F)
    (hu : ∀ i, wire (fun x => u x i) ∈ A) (k : ℕ) :
    ∃ B, A ⊆ B ∧ Store B (t+cost k b) ∧
      ∀ j, wire (fun x => feature e z u k x j) ∈ B := by
  obtain ⟨B,sub,hB,hpow⟩ := powers h e z hz k
  let f (j : Fin k) (x : Bits n) := feature e z u k x j
  refine ⟨bank f ∪ B,sub.trans Set.subset_union_right,?_,fun j => .inl (available f j)⟩
  unfold cost
  rw [← Nat.add_assoc,show k*(2*b) = card (Fin k)*(2*card (Fin b)) by simp]
  apply bulk hB f
  intro j C r sub' hC
  exact inner hC (fun i x => e (z x ^ j.val) i) (fun i x => u x i)
    (fun i => sub' (hpow j.val j.isLt.le i)) (fun i => sub' (sub (hu i)))

#print axioms Research.FieldStore.expand
#print axioms Research.FieldStore.tensor
#print axioms Research.FieldStore.multiply
#print axioms Research.FieldStore.powers
#print axioms Research.FieldStore.build
end Research.FieldStore
