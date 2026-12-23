import FWAfterCore
import FWAfterImprove
import FWAfterSelect

/-! Let the other party finish the substitution first. No advice about
    a core is needed to choose a gain and a genuinely sacrificed row. -/
namespace FinalWeave.After
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open AfterImprove (shared best)
open scoped Classical
noncomputable section
variable {p c v r j e d z : Bits} {F H R : Bits → Bits} {t E n q : ℕ}
    {T D : Finset Bits} {A : List Bits}

open LoopMax (preserves)
open AfterImprove (input)
variable {G J B : Bits → Bits}

def read (p c d : Bits) := Complexity.pair (Complexity.pair p c) d

def Find (J : Bits → Bits) :=
  ∀ p c d, ¬preserves p c d → lost p c d (J (read p c d))

def Improve (B : Bits → Bits) :=
  ∀ p c d r, move p c d r → best p c r (B (input p c d r)) ∧ shared p c d (B (input p c d r))

theorem programs (eq : Complexity.P=Complexity.NP) :
    ∃ J B : Bits → Bits, J∈FP ∧ B∈FP ∧ Find J ∧ Improve B := by
  obtain ⟨J,fast,find⟩ := AfterSelect.uniform eq
  obtain ⟨B,fp,select⟩ := AfterImprove.selector eq
  exact ⟨J,B,fast,fp,find,fun p c d r step => select p c d r (exists_best c step.1 step.2.2.1)⟩

def normalized (G B : Bits → Bits) (p c d r : Bits) :=
  G (Complexity.pair p (B (input p c d r)))

theorem normalize (law : Loop.liftSpec G) (improve : Improve B) (step : move p c d r) :
    let e := normalized G B p c d r
    LastStep.maximal p e ∧ G (Complexity.pair p e)=e ∧ best p c r e ∧ shared p c d e := by
  intro e
  obtain ⟨good,inc⟩ := improve p c d r step
  obtain ⟨top,sub,stop,_⟩ := law _ _ good.1
  have yes : demand p e r := sub r step.2.1 good.2.1
  refine ⟨top,stop,⟨top.1,yes,fun u fee gain past k len old new => ?_⟩,
    fun k len l h => sub k len (inc k len l h)⟩
  exact sub k len (good.2.2 u fee gain
    (fun i w a b => past i w a (sub i w b)) k len old new)

structure Turn (p c d r e j : Bits) : Prop where
  submitted : move p c d r
  restored : shared p c d e
  maximal : LastStep.maximal p e
  minimalLoss : best p c r e
  real : lost p c d j
  loss : lost p c e j
  apart : j≠r
  blocked : ∀ u : Bits, u.length≤p.length^3 → shared p c e u → ¬(demand p u r ∧ demand p u j)
  core : ∃ U, opposed p c e r j U

theorem turn (law : Loop.liftSpec G) (find : Find J) (improve : Improve B)
    (top : LastStep.maximal p c) (step : move p c d r) :
    let e := normalized G B p c d r
    let j := J (read p c e)
    G (Complexity.pair p e)=e ∧ Turn p c d r e j := by
  intro e j
  obtain ⟨fixed,stop,good,inc⟩ := normalize law improve step
  have new : move p c e r := ⟨fixed.1,step.2.1,good.2.1,step.2.2.2⟩
  have loss : lost p c e j := find _ _ _ (must_lose top new)
  have apart : j≠r := fun h => step.2.2.2 (h ▸ loss.2.1)
  exact ⟨stop,step,inc,fixed,good,original inc loss,loss,apart,indivisible good loss,
    common_core top.1 step.2.1 step.2.2.2 good loss⟩

theorem after (law : Loop.liftSpec G) (find : Find J) (improve : Improve B)
    (top : LastStep.maximal p c) (price : d.length≤p.length^3) (gain : ¬preserves p d c) :
    let r := J (read p d c)
    let e := normalized G B p c d r
    let j := J (read p c e)
    G (Complexity.pair p e)=e ∧ Turn p c d r e j :=
  turn law find improve top ⟨price,find p d c gain⟩

theorem Turn.keep (s : Turn p c d r e j) (typed : Feedback.Native.widthOK p A)
    (ca : agrees p c A) (da : agrees p d A) : agrees p e A :=
  ⟨s.maximal.1,fun k h => s.restored k (typed k h) (ca.2 _ h) (da.2 _ h)⟩

theorem Turn.outside (s : Turn p c d r e j) (a : Trail.Final F H p (t+1) T)
    (ca : agrees p c (log F H p t).tests) (da : agrees p d (log F H p t).tests) :
    agrees p e (log F H p t).tests ∧ r∉T ∧ j∉T ∧
      ∀ U, opposed p c e r j U → failure F H p t∉U := by
  have both := s.keep (a.prefixAt t (Nat.le_succ _)).1.typed ca da
  have same (k) (h : k∈T) : ¬demand p c k ↔ ¬demand p d k :=
    ((LastStep.held a ca).2.2 _ h).trans ((LastStep.held a da).2.2 _ h).symm
  refine ⟨both,fun h => (same _ h).mp s.submitted.2.2.2 s.submitted.2.2.1,
    fun h => (same _ h).mpr s.real.2.2 s.real.2.1,fun U data bad => ?_⟩
  have wrong := (LastStep.terminal a).2.2.1 _ ca
  have eq := (data.2.1.2.2 _ bad).mp wrong
  exact (LastStep.terminal a).2.2.1 _ both (eq.symm ▸ s.minimalLoss.2.1)

theorem Turn.mandatory (s : Turn p c d r e j) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (must : j∈Cube.forcedSet p) : ∀ k, lost p c e k → k=j :=
  solo valid no s.submitted.2.2.2 s.minimalLoss s.loss must

/-- Once the two answers are fixed, the strongest condition on a future
    short answer is expressed using the two old words, not a listed core. -/
theorem Turn.price (s : Turn p c d r e j) (v : Bits)
    (old : shared p c e v) (gain : demand p v r) (repair : demand p v j) :
    p.length^3<v.length := lt_of_not_ge fun fee => s.blocked v fee old ⟨gain,repair⟩

end
end FinalWeave.After
#print axioms FinalWeave.After.programs
#print axioms FinalWeave.After.normalize
#print axioms FinalWeave.After.turn
#print axioms FinalWeave.After.after
#print axioms FinalWeave.After.Turn.outside
#print axioms FinalWeave.After.Turn.mandatory
#print axioms FinalWeave.After.Turn.price
