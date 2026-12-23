import QuantFinal
import ShoreBoundary

/-! Connect the exact cofinal self-packet of the owner archive,
not a zero-padding example, to the priced native quantifier theorem.
The production time and state decoder belong to one compiled machine. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
open Quant
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j)
abbrev Qualified := {p : ℕ // Shore.real A p}
abbrev machine := fixedNativeDesc A

/-- Stage and flag are unused by the exact single-output version.
The live state and both clocks below are those of the same packet. -/
def family : Scale.Family (machine A) (Qualified A) where
  packet x := Shore.page A x.val
  start x := rawCompilerCheckpoint A (Shore.suffix x.val)
  deadline x := Shore.lengthBound A x.val
  state _ := Coast.Native.nativeTrialDecodeState (machine A)
  phase _ _ _ := true
  flag _ := .tru

theorem rules : ∃ q, Cross.Rows Shore.dom Shore.body Shore.width q := by
  obtain ⟨q,h⟩ := Shore.contract
  exact ⟨q,h.cheap,h.bound,h.domain,h.off⟩

theorem align (pad : ℕ) :
    Bridge.Link Shore.dom Shore.body Shore.width (Shore.page A pad) (machine A)
       (Shore.span A pad) (Shore.lengthBound A pad) (rawCompilerCheckpoint A (Shore.suffix pad))
       (Coast.Native.nativeTrialDecodeState (machine A)) := by
  have legal : Shore.page A pad∈Shore.dom := uniformCompactDomain_own A pad
  refine ⟨legal, Shore.packet_length A pad, ?_⟩
  intro C _ r _
  rw [Shore.applies,and_iff_right legal,Shore.worker]
  exact ⟨fun e => (List.cons.inj e).1,fun e => congrArg (fun b => [b]) e⟩

theorem links : Scale.links (family A) Shore.dom Shore.body Shore.width := by
  intro x
  change Bridge.Link _ _ _ (Shore.page A x.val) (machine A) (2*(Shore.page A x.val).length+3)
     (Shore.lengthBound A x.val) (rawCompilerCheckpoint A (Shore.suffix x.val))
     (Coast.Native.nativeTrialDecodeState (machine A))
  rw [←Shore.time_level]
  exact align A _

theorem legal : Pressure.legal (family A) := by
  intro x
  have neg := Shore.negative x.property
  rw [Shore.time_level] at neg
  refine ⟨⟨neg.stateFits,?_⟩,neg⟩
  change ∀ s : (machine A).toTM.Q, Coast.Native.nativeTrialDecodeState (machine A) s.val=some s
  intro s
  rw [Coast.Native.nativeTrialDecodeState,dite_eq_left s.isLt]
  exact congrArg some (Fin.ext rfl)

theorem no (x : Qualified A) :
    ¬Original Shore.dom Shore.width Shore.body ((family A).packet x) :=
  mt (Shore.original _).mpr (Shore.no x.property)

theorem no_guard (x : Qualified A) :
    ¬Binary.works (Scale.atPacket (family A) x) (Scale.n (family A) x) :=
  fun good => no A x (Pressure.packet (links A) good)

def fast := ∃ (a : ℕ) (U : ℕ → ℕ), A.DecidesInTime Shore.Q U ∧ BigO U (·^a)

theorem grows (speed : fast A) (bound : ℕ) :
    ∃ p : Qualified A, bound≤Scale.n (family A) p := by
  obtain ⟨a,U,h,t⟩ := speed
  obtain ⟨k,f⟩ := Shore.cofinal h t
  let pad := max k (2^bound)
  have big : bound<(selfPadded (nativePackedCompilerTM A) pad).length.size := by
    apply Nat.lt_size.mpr
    rw [selfPadded,List.length_append,List.length_replicate]
    exact (le_max_right _ _).trans (Nat.le_add_left _ _)
  refine ⟨⟨pad,(f pad (le_max_left _ _)).1⟩,?_⟩
  change bound≤(Shore.page A pad).length
  rw [Shore.page,selfPacket,pair_length,Nat.size_eq_bits_len]
  omega

theorem many (speed : fast A) : Side.manyNo (family A) := by
  intro bound
  obtain ⟨x,h⟩ := grows A speed bound
  exact ⟨x,h,no_guard A x⟩

theorem physical {q : Polynomial ℕ} {f : List Bool → List Bool}
    (rule : Cross.Rows Shore.dom Shore.body Shore.width q)
    (red : CorrectReduction Shore.bodyᶜ q f) (speed : fast A) :
    General.sweepFailure (family A) f := by
  intro bound
  obtain ⟨x,u⟩ := grows A speed bound
  let M := Elevator.Third.scanner
  exact ⟨x,u,_,Elevator.Third.Cache.machine M,
    (Cross.both red (Cross.sweep M _ _)).2.mp (mt (Cross.original rule _).mpr (no A x))⟩

theorem selected (eq : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (A : TM j), fast A := by
  have p : Shore.Q∈Complexity.P :=
    compact_SigmaP_two_in_P_under_collapse eq Shore.in_level
  obtain ⟨a,j,M,U,h,t⟩ := Set.mem_iUnion.mp p
  exact ⟨j,M,a,U,h,t⟩

theorem actual (speed : fast A) :
    ∃ k∈Stop.exits (machine A).toTM, ∃ s : Bool, General.recurring (family A) k s :=
  General.main (legal A) (many A speed)

theorem at_collapse (eq : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (A : TM j), fast A ∧
      ∃ k∈Stop.exits (machine A).toTM, ∃ s : Bool, General.recurring (family A) k s := by
  obtain ⟨j,M,h⟩ := selected eq
  exact ⟨j,M,h,actual M h⟩
end
end CoastlineQ.Own
#print axioms CoastlineQ.Own.links
#print axioms CoastlineQ.Own.legal
#print axioms CoastlineQ.Own.physical
#print axioms CoastlineQ.Own.at_collapse
