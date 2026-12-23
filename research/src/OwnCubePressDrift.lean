import OwnCubePressTransport

/-! Follow one actual archived failure through the installed code
generator and refuter. The next code passes the old failed row
but fails the other one. A correct original test distinguishes
the two arrival labels without invoking any hardness conjecture. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

open Feedback.Native (defend demand)
namespace Orbit
variable {m : Machines} {p x y c d : Bits}

def controller (m : Machines) (u : Bits) := m.R.fn (pair (pairFst u) (m.B.fn u))

theorem program (m : Machines) :
    controller m∈FP ∧
    (∀ p x y v, controller m (Implicit.request p x y v)=move m p x y v) ∧
    FPPred (fun u => u∉Shore.body) := by
  have a : m.B.fn∈FP := ⟨m.B.power,m.B.k,m.B.M,m.B.time,m.B.run,m.B.poly⟩
  have b : m.R.fn∈FP := ⟨m.R.power,m.R.k,m.R.M,m.R.time,m.R.run,m.R.poly⟩
  have fp := mem_FP_comp (mem_FP_pair pairFst_mem_FP a) b
  obtain ⟨_,contract⟩ := Shore.contract
  exact ⟨fp,fun _ _ _ _ => by simp [controller,move,issued,defend,Implicit.request],
    exists_decisionFn_of_mem_P (P_compl contract.cheap)⟩

theorem drift (h : Pair m p x y c d) :
    let next := issued m p x y x
    defend m.R.fn p c=x ∧ defend m.R.fn p next=y ∧
    next.length≤p.length^3 ∧ next≠c ∧
    ¬demand p c x ∧ demand p c y ∧ demand p next x ∧ ¬demand p next y ∧
    (∀ z, demand p next z ↔ demand p d z) ∧
    move m p x y x=y ∧ move m p x y y=x := by
  have bad : ¬demand p c x := fun yes => (h.left.pass h.valid x).mp yes rfl
  have old := (h.left.pass h.valid y).mpr (Ne.symm h.distinct)
  have new : Fault p (issued m p x y x) y := (h.travel true).1
  have clears := (new.pass h.valid x).mpr h.distinct
  refine ⟨(h.answer true).2,h.step true,new.1,?_,bad,old,clears,
    fun yes => (new.pass h.valid y).mp yes rfl,(h.travel true).2.2,h.step true,h.step false⟩
  intro eq
  exact bad (eq ▸ clears)

theorem retained (h : Pair m p x y c d) (F : Bool → Prop) (active : F true)
    (away : ¬F false) :
    let old := fun v => ¬demand p c v
    (∀ b, F b → old (defend m.R.fn p (label c d b))) ∧
    old x ∧ ¬old (move m p x y x) ∧ ¬Closed m p x y c d F old ∧
    (∀ C, Closed m p x y c d F C → C x ∧ C y) ∧
    (∀ k, seen m p x y c d F (2*k+1) y ∧ ¬follows m p x y c d F (2*k+1)) := by
  have ne : ¬demand p c x := fun pass => (h.left.pass h.valid x).mp pass rfl
  have new : demand p c (move m p x y x) := by
    have e : move m p x y x=y := h.step true
    rw [e];exact (h.left.pass h.valid _).mpr (Ne.symm h.distinct)
  refine ⟨?_,ne,not_not.mpr new,fun rule => rule.2 x ne new,fun C law => ?_,fun k => ?_⟩
  · intro b ok
    rw [(h.answer b).2]
    cases b
    · exact (away ok).elim
    exact ne
  · exact ⟨(least h F true).mp ⟨true,active⟩ C law,(least h F false).mp ⟨true,active⟩ C law⟩
  exact ⟨(odd h F k false).mpr active,mt (aligned h F _).mp away⟩

end Orbit

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.program
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.drift
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.retained
