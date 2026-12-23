import PaperPhysical

/-! Re-run the battery experiment at the corrected interface. Only
already-pressed words pass to the observer. No past physical board,
capacity trace, source formula, address or hidden clock is available
as an extra argument. The reader is one and the same for every
formula, history, current time and choice of fixed or moving task. -/
namespace Elevator.Paper.History
open Complexity Complexity.SAT
open Battery (Seed)
open scoped Classical
noncomputable section

abbrev W := List Bool
abbrev Log (t : ℕ) := (Fin t → W) × W × W
def publicLog (C : W → W) (φ : CNF) (a : Seed) (t : ℕ) : Log t :=
  (fun i => C (Battery.Panel.current φ a i.val),
    C (Battery.Panel.current φ a t), C (Battery.Panel.initial φ a))

def answers (C : W → W) (D : Language) :=
  ∀ φ a t, let z := publicLog C φ a t; (z.2.1∈D ↔ Battery.Panel.now φ a t) ∧
    (z.2.2∈D ↔ Battery.Panel.original φ a t)

theorem single_reader {C : W → W} (eq : Spectrum.Exact C) :
    ∃ D∈P, answers C D := by
  obtain ⟨D,p,h⟩ := Spectrum.constant_test eq
  exact ⟨D,p,fun φ a t => ⟨h _ _,h _ _⟩⟩

theorem common (φ : CNF) (no : ¬φ.Satisfiable) {C : W → W}
    (eq : Spectrum.Exact C) (a b : Seed) (t : ℕ) :
    publicLog C φ a t=publicLog C φ b t := by
  have all (u v : Bool) : C (Screen.board u φ)=C (Screen.board v φ) :=
    (eq _ _).mpr ((Spectrum.pair_iff _ _ _ _).mpr (by simp [Panel.active,no]))
  exact Prod.ext (funext fun _ => all _ _) (Prod.ext (all _ _) (all _ _))

theorem opposed {φ : CNF} (sat : φ.Satisfiable) {C : W → W}
    (eq : Spectrum.Exact C) (t : ℕ) :
    (publicLog C φ none t).1=(publicLog C φ (some t) t).1 ∧
    (publicLog C φ none t).2.1≠(publicLog C φ (some t) t).2.1 ∧
    (publicLog C φ none t).2.2≠(publicLog C φ (some t) t).2.2 := by
  have d : C (Screen.board false φ)≠C (Screen.board true φ) := by
    intro hit
    have same := (Spectrum.pair_iff _ _ _ _).mp ((eq _ _).mp hit)
    simp [Panel.active,sat] at same
  refine ⟨?_,?_,d⟩
  · funext i
    simp only [publicLog,Battery.Panel.current,Battery.fired,decide_eq_false (Nat.not_le.mpr i.isLt)]
  · simp only [publicLog,Battery.Panel.current,Battery.fired,le_refl,decide_true];exact d

theorem exact_after_press :
    (∃ D∈P, answers Spectrum.fold D) ∧
    (Spectrum.fold∈FP ↔ P=NP) ∧
    (∃ D∈P, answers Boundary.joint D) := by
  refine ⟨single_reader Spectrum.canonical,Spectrum.complete_cost,Panel.accepts,Panel.public_test,?_⟩
  have e (φ : CNF) (b : Bool) :
      Boundary.joint (Screen.board b φ)∈Panel.accepts ↔ Screen.board b φ∈Circuit.closed :=
    (Panel.same_task b φ (a:=[false,false]) rfl Middle.neutral).1
  exact fun φ a t => ⟨e _ _,e _ _⟩

end
end Elevator.Paper.History
#print axioms Elevator.Paper.History.common
#print axioms Elevator.Paper.History.opposed
#print axioms Elevator.Paper.History.exact_after_press
