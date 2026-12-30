import Mathlib.Data.Fintype.EquivFin
import Research.Circuits.BitStore

namespace Research.GroupedForm
open Research.B2 Research.LookupBank Research.BitStore Fintype
open scoped Classical

variable {n t m q g : ℕ} {A : Set (Table n)}

def combine (B : Fin m → Fin (q*g) → F)
    (u : Bits n → Fin m → F) (v : Bits n → Fin (q*g) → F) : Table n :=
  wire fun x => ∑ i, (∑ j, B i j * v x j) * u x i

/-- Each of the q groups has a table of all 2^g parities, shared by every
    row. Choosing a wire is free. Even without sharing inside one group,
    the table fits the budget reserved for it. -/
theorem physical (h : Store A t) (B : Fin m → Fin (q*g) → F)
    (u : Bits n → Fin m → F) (v : Bits n → Fin (q*g) → F)
    (hu : ∀ i, wire (fun x => u x i) ∈ A) (hv : ∀ j, wire (fun x => v x j) ∈ A) :
    MCSP (combine B u v) (t + q*2^g*g + m*q + 2*m) := by
  let e : Fin q × Fin g ≃ Fin (q*g) := Fintype.equivOfCardEq (by simp)
  let cell (p : Fin q × (Fin g → F)) (x : Bits n) :=
    ∑ j, p.2 j * v x (e (p.1,j))
  have cells : Store (bank cell ∪ A) (t+q*2^g*g) := by
    have cost : card (Fin q × (Fin g → F)) = q*2^g := by simp [F,ZMod.card]
    rw [← cost]
    apply bulk h cell
    intro p S r sub hs
    simpa only [card_fin] using linear hs p.2 (fun j x => v x (e (p.1,j)))
      (fun j => sub (hv _))
  let row := fun i x => ∑ j, B i j * v x j
  let pick (i : Fin m) (a : Fin q) := (a,fun j => B i (e (a,j)))
  have eq (i : Fin m) : row i = fun x => ∑ a, (1 : F) * cell (pick i a) x := by
    funext x
    unfold row
    rw [← Equiv.sum_comp e (fun j => B i j * v x j),Fintype.sum_prod_type]
    simp only [one_mul,pick,cell]
  have rows : Store (bank row ∪ (bank cell ∪ A)) (t+q*2^g*g+m*q) := by
    suffices Store (bank row ∪ (bank cell ∪ A)) (t+q*2^g*g+card (Fin m)*q) by
      simpa only [card_fin] using this
    apply bulk cells row
    intro i S r sub hs
    rw [eq i]
    simpa only [card_fin] using linear hs (fun _ => 1) (fun a => cell (pick i a))
      (fun a => sub (.inl (available cell _)))
  have out := inner rows row (fun i x => u x i) (fun i => .inl (available row i))
    (fun i => .inr (.inr (hu i)))
  rw [card_fin] at out
  exact out.finish (Set.mem_insert _ _)

#print axioms Research.GroupedForm.physical
end Research.GroupedForm
