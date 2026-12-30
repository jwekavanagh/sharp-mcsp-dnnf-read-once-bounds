import Research.Circuits.LookupBank
import Mathlib.Data.ZMod.Basic

namespace Research.BitStore
open Research.B2 Research.LookupBank Fintype Finset

abbrev F := ZMod 2
def output (a : F) := decide (a ≠ 0)
def input (b : Bool) : F := if b then 1 else 0

theorem decode : ∀ a, input (output a) = a := by decide
theorem encode : ∀ b, output (input b) = b := by decide

variable {n t : ℕ} {I : Type} {A B : Set (Table n)}

abbrev wire (f : Bits n → F) : Table n := fun x => output (f x)
def bank (f : I → Bits n → F) : Set (Table n) := Set.range (fun i => wire (f i))

theorem available (f : I → Bits n → F) (i : I) : wire (f i) ∈ bank f :=
  ⟨i,rfl⟩

theorem binary (h : Store A t) (op : F → F → F)
    {f g : Bits n → F} (hf : wire f ∈ A) (hg : wire g ∈ A) :
    Store (insert (wire (fun x => op (f x) (g x))) A) (t+1) := by
  have emit := h.gate (fun a b => output (op (input a) (input b))) hf hg
  simpa only [wire,decode] using emit

theorem bulk [Fintype I] (h : Store A t) (f : I → Bits n → F) (c : ℕ)
    (one : ∀ i B j, A ⊆ B → Store B j → Store (insert (wire (f i)) B) (j+c)) :
    Store (bank f ∪ A) (t+card I*c) := h.bulk _ c one

/-- A hardwired coefficient costs nothing in the binary update mask. -/
theorem linear [Fintype I] (h : Store A t) (a : I → F) (f : I → Bits n → F)
    (hf : ∀ i, wire (f i) ∈ A) :
    Store (insert (wire (fun x => ∑ i, a i * f i x)) A) (t+card I) := by
  classical
  suffices ∀ s : Finset I, Store (insert (wire (fun x => ∑ i ∈ s, a i * f i x)) A)
      (t+s.card) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [wire] using h.constant (output 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi,card_insert_of_notMem hi,← Nat.add_assoc]
    have emit := binary ih (fun u v => a i * u + v)
      (Set.mem_insert_of_mem _ (hf i)) (Set.mem_insert _ _)
    apply emit.keep _ (Nat.le_refl _)
    exact Set.insert_subset (Set.mem_insert _ _) (fun _ ht =>
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ht))

theorem products [Fintype I] (h : Store A t) (a : I → F)
    (f g : I → Bits n → F) (hf : ∀ i, wire (f i) ∈ A) (hg : ∀ i, wire (g i) ∈ A) :
    Store (insert (wire (fun x => ∑ i, a i * (f i x * g i x))) A) (t+2*card I) := by
  let r := fun i x => f i x * g i x
  have emit := bulk h r 1 (fun i _ _ sub hj => binary hj (· * ·) (sub (hf i)) (sub (hg i)))
  have sum := linear emit a r (fun i => Or.inl (available r i))
  apply sum.keep _ (by omega)
  exact Set.insert_subset (Set.mem_insert _ _) (fun _ ht => Set.mem_insert_of_mem _ (.inr ht))

theorem inner [Fintype I] (h : Store A t)
    (f g : I → Bits n → F) (hf : ∀ i, wire (f i) ∈ A) (hg : ∀ i, wire (g i) ∈ A) :
    Store (insert (wire (fun x => ∑ i, f i x * g i x)) A) (t+2*card I) := by
  simpa only [one_mul] using products h (fun _ => 1) f g hf hg

#print axioms Research.BitStore.decode
#print axioms Research.BitStore.encode
#print axioms Research.BitStore.available
#print axioms Research.BitStore.binary
#print axioms Research.BitStore.bulk
#print axioms Research.BitStore.linear
#print axioms Research.BitStore.products
#print axioms Research.BitStore.inner
end Research.BitStore
