import OwnCubePressDrift

/-! At a common number of feedback steps we can either test
the original location or follow the transported condition. Both
readings come from the same actual orbit. The first odd step on
the fault branch implements exactly the two previous orders. -/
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

open Weave.OddCube (Corner)
open Feedback.Native (defend demand)
namespace Orbit
variable {m : Machines} {p x y c d z : Bits} {n E : ℕ} {P : Pairs p n}
    {f : Slot E → Input n} (h : Pair m p x y c d)

def test (m : Machines) (p x y c d : Bits) (F : Bool → Prop) (t : ℕ) (lock : Bool) :=
  if lock then follows m p x y c d F t else seen m p x y c d F t y

include h
theorem orders (board w : Bits) :
    let F := fibre board w
    (firstP board w ↔ ∃ t, seen m p x y c d F t y) ∧
    (firstP board w ↔ ∀ C, Closed m p x y c d F C → C y) ∧
    (∀ t, firstNP board w ↔ follows m p x y c d F t) ∧
    (∀ k, firstNP board w ↔ seen m p x y c d F (2*k) y) ∧
    ∀ k, seen m p x y c d F (2*k+1) y ↔ F true := by
  let F := fibre board w
  have a : firstP board w ↔ suppress F false := and_iff_right rfl
  have b : firstNP board w ↔ F false := by
    simp [firstNP,pin,suppress,F]
  exact ⟨a.trans (all_times h F false).symm,a.trans (least h F false),
    fun t => b.trans (aligned h F t).symm,fun k => b.trans (even h F k false).symm,
    fun k => odd h F k false⟩

theorem field (s : Supply) (P : Pairs p n) (z : Bits)
    (left right : Input n) (dir : Bool) (k : ℕ) :
    let b := middle P z
    let w := queryWord P left right
    let F := fibre b w
    (seen m p x y c d F (2*k+1) y ↔ z∈SAT.language) ∧
    (follows m p x y c d F (2*k+1) ↔ left=right) ∧
    (seen m p x y c d F (2*k+1) y ∧ ¬follows m p x y c d F (2*k+1) ↔
      z∈SAT.language ∧ left≠right) ∧
    (z∈SAT.language → ∀ lock, observe s dir lock b w=true ↔
      test m p x y c d F (2*k+1) lock) := by
  obtain ⟨zero,one⟩ := actual_fibre P z left right
  let F := fibre (middle P z) (queryWord P left right)
  have a : seen m p x y c d F (2*k+1) y ↔ z∈SAT.language :=
    (odd h F k false).trans one
  have b : follows m p x y c d F (2*k+1) ↔ left=right := (aligned h F _).trans zero
  refine ⟨a,b,and_congr a (not_congr b),fun sat lock => ?_⟩
  cases lock
  · exact (free_bit s P z left right dir).trans
      ((iff_of_true (.inr sat) sat).trans a.symm)
  exact (locked_bit s P z left right dir).trans b.symm

theorem escaped (P : Pairs p n) (z : Bits) (sat : z∈SAT.language)
    (left right : Input n) (ne : left≠right) :
    let F := fibre (middle P z) (queryWord P left right)
    let old := fun v => ¬demand p c v
    (∀ b, F b → old (defend m.R.fn p (label c d b))) ∧
    old x ∧ ¬old (move m p x y x) ∧ ¬Closed m p x y c d F old ∧
    (∀ C, Closed m p x y c d F C → C x ∧ C y) ∧
    (∀ k, seen m p x y c d F (2*k+1) y ∧ ¬follows m p x y c d F (2*k+1)) := by
  obtain ⟨zero,one⟩ := actual_fibre P z left right
  exact retained h _ (one.mpr sat) (mt zero.mp ne)

def through (m : Machines) (x y c d : Bits) (P : Pairs p n) (z : Bits)
    (f : Slot E → Input n) (e : Corner ↪ Slot E) (k : ℕ) (S : Finset (Slot E)) :
    FinalWeave.Kernel.Panel := fun i j => decide (∃ a,
      test m p x y c d (fibre (middle P z) (row P f e i a)) (2*k+1) (decide (e i∉S)) ∧ a≠j)

theorem panel (s : Supply) (P : Pairs p n) (z : Bits) (sat : z∈SAT.language)
    (f : Slot E → Input n) (e : Corner ↪ Slot E) (k : ℕ) (S : Finset (Slot E)) (dir : Bool) :
    through m x y c d P z f e k S=sectionCube s P z f S dir e := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [through,sectionCube,realCube,decide_eq_true_iff,decide_eq_true_iff]
  refine exists_congr fun a => and_congr_left fun _ => ?_
  exact ((field h s P z (f (e i)) (f (e a)) dir k).2.2.2 sat _).symm

end Orbit

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.orders
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.field
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.escaped
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.panel
