import BatteryRead

/-! Three different quantifiers: ambiguity for a fixed panel under
delayed observations; a single public counterexample for each P
language; and a uniform P decision on the whole panel family.
Only the latter two address the original open obligation. -/
namespace Elevator.Battery.Panel
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

def lostNow : Language :=
  {x | ¬Decision.solved (observe (Screen.base x) native) (now (Screen.base x))}
def lostFixed : Language :=
  {x | ¬Decision.solved (observe (Screen.base x) native) (original (Screen.base x))}

theorem test :
    lostNow=Screen.necessary ∧ lostFixed=Screen.necessary ∧
    NPComplete lostNow ∧ NPComplete lostFixed := by
  have e := Screen.activation.1.trans Screen.sharp.1
  have a : lostNow=Screen.necessary := by
    rw [e];ext x
    exact (separation _).1.trans (Screen.holds x)
  have b : lostFixed=Screen.necessary := by
    rw [e];ext x
    exact (separation _).2.trans (Screen.holds x)
  exact ⟨a,b,by rw [a];exact Screen.activation.2.2,by rw [b];exact Screen.activation.2.2⟩

def fullDecision :=
  ∃ L∈P, ∀ (x : Bits) (a : Seed),
    initial (Screen.base x) a∈L ↔ original (Screen.base x) a 0

def oneMiss :=
  ∀ L∈P, ∃ x, Outside.mistake L (initial (Screen.base x) (some 0))

theorem public_decision : fullDecision ↔ P=NP := by
  constructor
  · rintro ⟨L,p,ok⟩
    exact Screen.collapse p (fun x => ok x (some 0))
  · exact fun e => ⟨Circuit.closed,Circuit.fixed_level.2.1.mpr e,fun _ _ => Iff.rfl⟩

theorem one_miss_iff : oneMiss ↔ P≠NP := by
  constructor
  · intro h eq
    obtain ⟨x,bad⟩ := h Circuit.closed (Circuit.fixed_level.2.1.mpr eq)
    exact bad Iff.rfl
  · intro ne L p
    by_contra h
    exact ne (Screen.collapse p (fun x => not_not.mp (fun e => h ⟨x,e⟩)))

theorem main :
    (∀ φ : CNF, φ.Satisfiable →
      (¬Decision.solved (observe φ native) (original φ)) ∧
      (¬Decision.solved (observe φ native) (now φ)) ∧
      (∀ b, Screen.board b φ∈checkBit ↔ Screen.board b φ∈Circuit.closed)) ∧
    checkBit∈P ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ oneMiss) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ¬fullDecision) := by
  exact ⟨fun φ sat => ⟨(separation φ).2.mpr sat,(separation φ).1.mpr sat,true_source sat⟩,
    fast,Positive.Lap.r1_strength.trans one_miss_iff.symm,
    Positive.Lap.r1_strength.trans (not_congr public_decision).symm⟩

end
end Elevator.Battery.Panel
#print axioms Elevator.Battery.Panel.test
#print axioms Elevator.Battery.Panel.main
