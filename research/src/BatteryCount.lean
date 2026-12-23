import BatteryAnchor
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

/-! A new rival eliminated by the next reading is used at most
once. This counts genuine calibration events, not the amount of
time before they occur. The finite hidden-clock example is tight. -/
namespace Elevator.Decision
open scoped Classical
noncomputable section
variable {X J : Type} {O : ℕ → Type} {h : X → (t : ℕ) → O t}

def refresh (h : X → (t : ℕ) → O t) (a : X) (i : ℕ) :=
  ∃ b, h a i=h b i ∧ h a (i+1)≠h b (i+1)

theorem count [Fintype X] [Fintype J] (mem : Recall h) (a : X)
    (times : J → ℕ) (inj : Function.Injective times)
    (new : ∀ j, refresh h a (times j)) :
    Fintype.card J+1 ≤ Fintype.card X := by
  choose b before after using new
  have ne (j) : a≠b j := fun z => after j (congrArg (fun y => h y (times j+1)) z)
  have order (i j) (eq : b i=b j) : times j≤times i := by
    by_contra! lt
    exact after i (mem lt (by rw [eq];exact before j))
  let encode : Option J → X
    | none => a
    | some j => b j
  have distinct : Function.Injective encode := by
    rintro (_|i) (_|j) e
    · rfl
    · exact (ne j e).elim
    · exact (ne i e.symm).elim
    · have t := le_antisymm (order j i e.symm) (order i j e)
      exact congrArg some (inj t)
  simpa only [Fintype.card_option] using Fintype.card_le_of_injective encode distinct

theorem bits {n : ℕ} {v : (Fin n → Bool) → (t : ℕ) → O t}
    (mem : Recall v) (a : Fin n → Bool) (r : ℕ)
    (new : ∀ i<r, refresh v a i) : r<2^n := by
  have z := count (h:=v) mem a (fun i : Fin r => i.val) Fin.val_injective (fun i => new _ i.isLt)
  rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at z
  exact z

end
end Elevator.Decision

namespace Elevator.Battery
open scoped Classical
noncomputable section

abbrev Worlds (m : ℕ) := Option (Fin (m+1))
def finiteTrace (m : ℕ) (a : Worlds m) (t : ℕ) := log (a.map Fin.val) t

theorem tight_count (m : ℕ) :
    Decision.Recall (finiteTrace m) ∧
    (∀ j<m+1, Decision.refresh (finiteTrace m) none j) ∧
    ¬(∀ j<m+2, Decision.refresh (finiteTrace m) none j) ∧
    Fintype.card (Worlds m)=m+2 := by
  have h : Decision.Recall (finiteTrace m) := fun le e => remembers le e
  have size : Fintype.card (Worlds m)=m+2 := by
    simp only [Worlds,Fintype.card_option,Fintype.card_fin]
  refine ⟨h,fun j lt => ⟨some ⟨j,lt⟩,first_appearance j⟩,?_,size⟩
  intro p
  have b := Decision.count (h:=finiteTrace m) h none (fun i : Fin (m+2) => i.val) Fin.val_injective (fun i => p _ i.isLt)
  rw [size,Fintype.card_fin] at b
  omega

end
end Elevator.Battery
#print axioms Elevator.Decision.bits
#print axioms Elevator.Battery.tight_count
