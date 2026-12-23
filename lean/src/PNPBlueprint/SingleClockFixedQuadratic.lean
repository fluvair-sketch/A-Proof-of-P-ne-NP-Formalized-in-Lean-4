import PNPBlueprint.SingleClockClosedCompiler
import Complexitylib.Models.TuringMachine.UTM.ClockConstructible

namespace PNPBlueprint.FixedAlternation
open Complexity

private theorem quadratic_stock : ∃ (clk : TM 8) (C : Nat),
    TM.ClockWitness clk C (fun n => (n+1)^2) :=
  TM.clockConstructible_iff.mp (TM.clockConstructible_pow 2 (by decide))

/-- Select the pinned upstream degree-two power-clock witness once.
This construction is independent of the packet language and its decider. -/
noncomputable def fixedNativeQuadraticClock : TM 8 :=
  Classical.choose quadratic_stock

noncomputable def fixedNativeQuadraticClockConstant : Nat :=
  Classical.choose (Classical.choose_spec quadratic_stock)

theorem fixedNativeQuadraticClock_spec :
    TM.ClockWitness fixedNativeQuadraticClock fixedNativeQuadraticClockConstant
      (fun n => (n+1)^2) :=
  Classical.choose_spec (Classical.choose_spec quadratic_stock)

/-- Agreement is required for the very same Q on the actual selected
diagonal clock, not for an arbitrary numerical clock with a different TM. -/
theorem singleClock_native_fixed_quadratic {Q : Language}
    (hPacket : P = NP → Q ∈ P)
    (hAgree : SmallOwnMutableAgreement Q fixedNativeQuadraticClock) : P ≠ NP :=
  singleClock_native_from_agreement fixedNativeQuadraticClock_spec hPacket hAgree

theorem singleClock_native_exists_clock :
    ∃ (clk : TM 8) (C : Nat),
      TM.ClockWitness clk C (fun n => (n+1)^2) ∧
      ∀ Q : Language, (P = NP → Q ∈ P) →
        SmallOwnMutableAgreement Q clk → P ≠ NP :=
  ⟨fixedNativeQuadraticClock, fixedNativeQuadraticClockConstant,
    fixedNativeQuadraticClock_spec, fun _ => singleClock_native_fixed_quadratic⟩

#print axioms fixedNativeQuadraticClock_spec
#print axioms singleClock_native_fixed_quadratic
#print axioms singleClock_native_exists_clock
end PNPBlueprint.FixedAlternation
