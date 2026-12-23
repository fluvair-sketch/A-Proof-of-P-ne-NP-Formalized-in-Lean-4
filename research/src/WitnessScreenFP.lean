import WitnessScreenLength
import WitnessScreenPins
import LapClosure

/-! Locate the remaining quantifier on a single specified family of
two-bit-address public instances. The pair is produced by the existing
uniform encoders. The truth of the flag is not supplied separately.
No assumed strict joint discount is imported. -/
namespace Elevator.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

def base (x : Bits) := (Lift.canonical x).choose
theorem encode (x : Bits) : ThreeSAT.reduction x=(base x).encode :=
  (Lift.canonical x).choose_spec.1
theorem holds (x : Bits) : (base x).Satisfiable ↔ x∈SAT.language := by
  rw [ThreeSAT.mem_language_iff_reduction_mem x,encode,ThreeSAT.encode_mem_language_iff,
    and_iff_right (show (base x).Is3CNF from (Lift.canonical x).choose_spec.2)]

def printed (b : Bool) (x : Bits) := board b (base x)
theorem uniform (b : Bool) : printed b∈FP := by
  have q : (fun x => (source b (base x)).encode)∈FP := by
    refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP (pins b).encode)
      (CodeWindows.shift_fp (UnaryFn.const 6) ThreeSAT.reduction_mem_FP)) ?_
    intro x
    simp only [source,CNF.encode_append,encode,CodeWindows.shift_formula]
  exact Static.pack_fp q (UnaryFn.const 2)

theorem observation (x : Bits) :
    (printed false x).length=(printed true x).length ∧
    printed false x≠printed true x ∧
    (∀ b, ¬Outside.onWall (printed b x) ∧ printed b x∈Wall.control) ∧
    printed false x∈Circuit.closed ∧ (printed true x∉Circuit.closed ↔ x∈SAT.language) := by
  refine ⟨same_size _,distinct _,fun b => ⟨outside _ _,blind _ _⟩,?_,?_⟩
  · rw [printed,language];simp
  · rw [printed,language,not_not,holds];simp

def conflict : Language := {x | printed false x∈Circuit.closed ∧ printed true x∉Circuit.closed}
def errors : Language := {x | Outside.mistake Wall.control (printed true x)}

theorem sharp : conflict=SAT.language ∧ errors=SAT.language ∧
    NPComplete conflict ∧ NPComplete errors := by
  have a : conflict=SAT.language := by
    ext x
    have e := (observation x).2.2.2
    exact (and_iff_right e.1).trans e.2
  have b : errors=SAT.language := by
    ext x
    simp only [errors,Set.mem_ofPred_eq,printed,mismatch,holds,true_and]
  exact ⟨a,b,a.symm ▸ SAT.NPComplete_language,b.symm ▸ SAT.NPComplete_language⟩

/-- Restrict even to languages agreeing with the entire old test
family. Only the b=true slice is needed for the remaining obligation. -/
def escape := ∀ L∈P, Outside.agrees L → ∀ m : ℕ,
  ∃ x, m<(printed true x).length ∧ Outside.mistake L (printed true x)

theorem collapse {L : Language} (fast : L∈P)
    (good : ∀ x, printed true x∈L ↔ printed true x∈Circuit.closed) :
    P=NP := by
  have red : SAT.language ≤ₚ Lᶜ := by
    refine ⟨_,uniform true,fun x => ?_⟩
    rw [Set.mem_compl_iff,good]
    exact (observation x).2.2.2.2.symm
  exact SAT.NPHard_language.P_eq_NP_of_mem_P (red.mem_P (P_compl fast))

theorem remaining : escape ↔ P≠NP := by
  constructor
  · intro h
    apply Outside.exact_obligation.mp
    intro L p a m
    obtain ⟨x,big,e⟩ := h L p a m
    exact ⟨_,big,outside true _,e⟩
  · intro ne L fast _ m
    by_contra! none
    apply ne
    apply collapse (Outside.quick fast m)
    intro x
    by_cases h : (printed true x).length≤m
    · simp [Outside.patched,h]
    · have e : printed true x∈L ↔ printed true x∈Circuit.closed :=
        not_not.mp (none x (lt_of_not_ge h))
      simpa only [Outside.patched,Set.mem_ofPred_eq,ite_eq_right h] using e

theorem replay : PNP.ArithmeticTransfer.SourceTransfer ↔ escape :=
  Positive.Lap.r1_strength.trans remaining.symm

end
end Elevator.Screen
#print axioms Elevator.Screen.uniform
#print axioms Elevator.Screen.sharp
#print axioms Elevator.Screen.replay
