import CrossingSignal
import OwnDichotomy
import OriginDensity

/-! One admissible source and one uniform response for all inputs, including both public holonomy monitors at every price. The same source budget is re-used. No appeal to the unproved transfer occurs. This is a compatibility implication under its explicit premise. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint SourceTransfer)
open BarrierRoundTrip.Positive.Lap (ledger precision fullPrice RunsOn)
open AnyTicket.Quartet

def exactBills (S : Supply) (H : Bits → Bits) :=
  ∀ x : Bits,
    let u := BarrierRoundTrip.LapPrice.joint S (ledger (Scope.Arity.run H) x)
    let q := precision x
    u.precise q ∧ u.first.price q=fullPrice x ∧ u.second.price q=0 ∧
    u.charge q=fullPrice x ∧ ∀ v : Joint S (BarrierRoundTrip.Shores.span x),
      v.precise q → u.charge q≤v.charge q

theorem compatible (S : Supply) :
    ∃ (j : ℕ) (M : TM j) (H : Bits → Bits),
      fast M ∧ all_scales M ∧
      H∈FP ∧ Scope.Arity.complete H ∧ RunsOn (fun _ => True) (Scope.Arity.run H) ∧
      exactBills S H ∧ ∀ z, ¬Fourth.discount (Scope.Arity.run H) z := by
  have e := Source.supply ⟨S⟩
  obtain ⟨j,a,M,⟨T,d,w⟩,r,_⟩ := same_assumption e
  obtain ⟨H,p,g,y⟩ := Scope.Arity.efficient.mpr e
  refine ⟨j,M,H,⟨a,T,d,w⟩,r,p,g,y,Scope.Arity.full g S,fun z => ?_⟩
  exact mt (BarrierRoundTrip.Positive.Lap.strict_on_first _ _).mp (Scope.Arity.no_miss g _)

theorem exact_status (h : Nonempty Supply) :
    (∃ (j : ℕ) (M : TM j), fast M ∧ all_scales M) ∧
    (∀ k, 0<k → Origin.manyErrors TraceEval.Whole k) ∧
    (∀ S : Supply, ∃ H∈FP, Scope.Arity.complete H ∧ exactBills S H) := by
  obtain ⟨s⟩ := h
  obtain ⟨j,M,H,q,g,v,l,_,b,_⟩ := compatible s
  exact ⟨⟨j,M,q,g⟩,Origin.all_lengths (Source.supply ⟨s⟩),fun S => ⟨H,v,l,Scope.Arity.full l S⟩⟩

theorem unresolved :
    SourceTransfer ↔ ∀ R∈FP, ∃ x∈Complexity.SAT.language,
      ¬Scope.Arity.permits (AnyTicket.start x) (R (AnyTicket.start x)) := AnyTicket.universal

end
end KnotRoundTrip.Next.Crossing
