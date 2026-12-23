import ShoreQ
import CoastSummary
import PNPBlueprint.Tools.AnyLocalGuardActualQ

/-! Exactly the old actualCompactQ 2 X³ at its original row length.
No assumption about prefix queries is used in this equivalence. -/
namespace KnotRoundTrip.Next.Shore
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {D : TMDesc} {k t w j : ℕ}
open PNPBlueprint.FixedAlternation
open Coast (Contract Request Linked)
open CoastlineQ (Original)

def dom : Language := {p | uniformCompactDomain p}
def body : Language := uniformCompactPBody actualMeteredPhaseWord 2
def width := uniformCompactRowLength 2
def rawTest (p c r : Bits) :=
  uniformCompactWorker actualMeteredPhaseWord 2 (pair (pair p c) r)
/- Source: SingleClockUniformCompactAlternation.lean, lines 48–62
   Original bodies, local namespace. -/
private theorem uniformCompactWorker_singleton (phaseReader : List Bool → List Bool)
    (k : Nat) (z : List Bool) : ∃ b : Bool, uniformCompactWorker phaseReader k z = [b] := by
  classical
  unfold uniformCompactWorker virtualTrialDispatcher
  dsimp only
  split
  · unfold virtualInitArm
    split <;> exact ⟨_,rfl⟩
  · split
    · unfold virtualStepArm
      split <;> exact ⟨_,rfl⟩
    · split
      · unfold rawForbidLiteralArm
        split <;> exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩

theorem applies (p c r : Bits) :
    pair (pair p c) r∈body ↔ p∈dom ∧ rawTest p c r=[true] := by
  have q : ∃ b, rawTest p c r=[b] := uniformCompactWorker_singleton _ _ _
  obtain ⟨b,e⟩ := q
  simp only [body,uniformCompactPBody,Set.mem_ofPred_eq,pairFst_pair]
  change uniformCompactDomain p ∧ (rawTest p c r).head?.getD false=true ↔ _
  rw [e];cases b <;> simp [dom]

theorem contract : ∃ q, Contract dom body width q := by
  obtain ⟨q,t⟩ := uniformCompactRowLength_poly 2
  refine ⟨q,uniformCompactPBody_P actualMeteredPhaseWord_mem_FP _,t,fun p c r e =>
    ((applies p c r).mp e).1,fun p c r v n =>
      (applies _ _ _).mpr ⟨v,uniformCompactWorker_bad_row _ _ _ _ _ n⟩⟩

theorem original (p : Bits) : p∈Q ↔ Original dom width body p := by
  constructor
  · rintro ⟨a,c,l,q⟩
    exact ⟨a,c,by simpa only [Polynomial.eval_pow,Polynomial.eval_X] using l,
      fun r t => (applies _ _ _).mpr ⟨a,q r t⟩⟩
  rintro ⟨a,c,l,q⟩
  exact ⟨a,c,by simpa only [Polynomial.eval_pow,Polynomial.eval_X] using l,
    fun r t => ((applies _ _ _).mp (q r t)).2⟩

theorem equivalence : Q=Request dom body width := Set.ext original

theorem solutions (e : P=NP) :
    (∃ F∈FP, ∀ p, p∈Q ↔ Coast.Eligible dom body width p (F p)) ∧
    ∃ R∈FP, Coast.uniformRow dom body width R := by
  obtain ⟨_,h⟩ := contract
  obtain ⟨F,p,t⟩ := Coast.search h e
  exact ⟨⟨F,p,fun x => (original _).trans (t x)⟩,Coast.audit h e⟩

theorem hinge (M : TM k) :
    ∃ f∈FP, (∀ d, (fun x => Coast.sheet f (pairFst x) (pairSnd x) d)∈FP) ∧
      (∀ p c d, Overall.compress (Coast.sheet f p c d)=Coast.witnessBoard f p c d) ∧
      ∀ p, p∈Q ↔ ∃ c : Bits, c.length≤p.length^3 ∧
        Coast.witnessBoard f p c false∈Overall.Fold.Leaf.decision M := by
  obtain ⟨_,h⟩ := contract
  obtain ⟨f,q,a,b,c⟩ := Coast.paid h M
  exact ⟨f,q,a,b,fun _ => (original _).trans (c _)⟩
end
end KnotRoundTrip.Next.Shore
