import FWQuantDirection
import OwnCubeOriginNames

/-! Semantic renaming on a fixed page cannot move a terminal mixed
    failure into the array of mandatory singleton-fault addresses. -/
namespace FinalWeave.QuantNames
open Complexity Complexity.CircuitCode KnotRoundTrip.Next Coast.Native
open Feedback.Native (agrees demand)
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own Quant
open CoastlineQ.Own.Cube (Fault forcedSet member compulsory main_row)
open CoastlineQ.Own.Cube.Bundle (Trail)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open CoastlineQ.Own.Cube.OriginCut (Relabel)
open CoastlineQ.Own.Cube.Observation (checks)
open PNP.Replay (Slot)
open scoped Classical
noncomputable section
variable {p c x y z : Bits} {F H f : Bits → Bits} {t E j l : ℕ} {T : Finset Bits}
    {A : TM j} {C D G : RawCircuit}

theorem passes (a : Trail.Final F H p (t+1) T)
    (free : failure F H p t ∉ forcedSet p)
    (keep : agrees p c (log F H p t).tests)
    (must : z∈forcedSet p) : demand p c z := by
  have hit := (member.mp must).2 _ a.core
  by_contra bad
  have e := ((LastStep.held a keep).2.2 z hit).mp bad
  exact free (e ▸ must)

theorem transport (a : Trail.Final F H p (t+1) T)
    (free : failure F H p t ∉ forcedSet p)
    (keep : agrees p c (log F H p t).tests)
    (len : z.length=Shore.width p) (bad : ¬demand p c z)
    (rel : Relabel p f) :
    (f z).length=Shore.width p ∧ ¬demand p c (f z) ∧ f z∉forcedSet p := by
  obtain ⟨typed,same⟩ := rel z (checks.mpr len)
  have fail : ¬demand p c (f z) := mt (same c keep.1).mpr bad
  exact ⟨checks.mp typed,fail,fun must => fail (passes a free keep must)⟩

theorem outside (off : z∉forcedSet p) (b : Port.Board E) (page : b.page=p)
    (i : Slot E) : z ≠ b.row i := by
  subst p
  intro e
  exact off (e.symm ▸ member.mpr (compulsory (main_row b i)))

def Moved (p c z : Bits) :=
  ∀ f : Bits → Bits, Relabel p f →
    (f z).length=Shore.width p ∧ ¬demand p c (f z) ∧ f z∉forcedSet p ∧
      ∀ (E : ℕ) (b : Port.Board E), b.page=p → ∀ i, f z ≠ b.row i

theorem renamed (a : Trail.Final F H p (t+1) T)
    (free : failure F H p t ∉ forcedSet p)
    (keep : agrees p c (log F H p t).tests)
    (len : z.length=Shore.width p) (bad : ¬demand p c z) : Moved p c z := by
  intro f rel
  obtain ⟨s,r,n⟩ := transport a free keep len bad rel
  exact ⟨s,r,n,fun _ b h => outside n b h⟩

variable (a : Trail.Final F H (Shore.page A l) (t+1) T)
    (free : failure F H (Shore.page A l) t ∉ forcedSet (Shore.page A l))
    (one : Fault (Shore.page A l) C.encode x)
    (other : Fault (Shore.page A l) D.encode y)
    (read : ∀ w : Bits, w.length=width (Select.packet A l).w →
      Binary.observe G w=(Binary.observe C w || Binary.observe D w))
    (keep : agrees (Shore.page A l) G.encode (log F H (Shore.page A l) t).tests)

def Persistent (A : TM j) (l : ℕ) (C D G : RawCircuit) (z : Bits) :=
  Borrow.mixed (Select.packet A l) C D z ∧ Moved (Shore.page A l) G.encode z ∧
    ∀ f : Bits → Bits, Relabel (Shore.page A l) f → Borrow.mixed (Select.packet A l) C D (f z)

include a free one other read keep
theorem persists (len : z.length=Shore.width (Shore.page A l))
    (mis : Borrow.mixed (Select.packet A l) C D z) : Persistent A l C D G z := by
  have bad : ¬demand (Shore.page A l) G.encode z := by
    intro hit
    have test := (Cube.Block.worker A l G z).mp hit
    have eq := ShoreGuard.reads (Select.packet A l) G (Borrow.output C D Bool.or)
      (fun w h => (congrArg (fun b => b=true) (read w h)).to_iff)
    rw [eq] at test
    obtain ⟨i,m,addr,v,dec,active,_,_,old,after⟩ := mis
    rw [Cube.Pinned.GoodAt,testTrialBits,dec] at test
    exact Bool.false_ne_true (after.symm.trans ((Stop.transition ..).mp test active old))
  have moved := renamed a free keep len bad
  refine ⟨mis,moved,fun f rel => ?_⟩
  obtain ⟨_,failed,off,_⟩ := moved f rel
  exact LastStep.mixed_at one other read off failed

theorem terminal :
    let z := failure F H (Shore.page A l) t
    z∈T ∧ Persistent A l C D G z ∧
      ∃ r, r∉T ∧ r≠z ∧ Persistent A l C D G r := by
  obtain ⟨inT,first,r,absent,distinct,size,second⟩ :=
    LastStep.last_two_mixed a free one other read keep
  exact ⟨inT,persists a free one other read keep (a.core.typed _ inT) first,
    r,absent,distinct,persists a free one other read keep size second⟩

end
end FinalWeave.QuantNames
#print axioms FinalWeave.QuantNames.passes
#print axioms FinalWeave.QuantNames.transport
#print axioms FinalWeave.QuantNames.outside
#print axioms FinalWeave.QuantNames.renamed
#print axioms FinalWeave.QuantNames.persists
#print axioms FinalWeave.QuantNames.terminal
