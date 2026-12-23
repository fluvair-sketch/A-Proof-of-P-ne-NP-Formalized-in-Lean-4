import FWBorrowIssued
import FWBorrowSquare
import QuantAssemble

/-! Return to the original cube, keeping the packet and all marked
    positions fixed. A change of candidate changes the reduction input.
    Equality of the two panels does not identify physical runs. -/
namespace FinalWeave.Borrow
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own Quant
open CoastlineQ.Own.Cube (Fault)
open CoastlineQ.Own.Cube.OriginCut
open Pairs (Input)
open PNP.Replay (Slot)
open _root_.Weave.OddCube (Corner)
open scoped Classical
noncomputable section
variable {j l t n E : ℕ} {A : TM j} {C D : RawCircuit} {x y p a b : Bits}
    {R : Bits → Bits}

theorem equal_panels (P : Pairs p n) (f : Slot E → Input n) (e : Corner ↪ Slot E)
    (source : Press.SourceTest R) (valid : p∈Shore.dom) (inj : Function.Injective f)
    (left : ¬Crossing.Full p a) (right : ¬Crossing.Full p b) (lock : Bool) :
    Press.cube P (R (Complexity.pair p a)) f e lock =
      Press.cube P (R (Complexity.pair p b)) f e lock := by
  funext i k
  apply Bool.eq_iff_iff.mpr
  cases lock
  · rw [Press.free P _ f e inj,Press.free P _ f e inj]
    exact iff_of_true (.inr ((Press.source_iff source valid).mpr left))
      (.inr ((Press.source_iff source valid).mpr right))
  rw [Press.pinned P _ f e inj,Press.pinned P _ f e inj]

/-- Separate the native compiler from the comparison theorem so that
    the latter is independent of the way p is generated. -/
theorem compiled (real : Bare.RealAt A l t x)
    (one : Fault (Shore.page A l) C.encode x) (other : Fault (Shore.page A l) D.encode y)
    (wc : C.WellFormed (width (Select.packet A l).w))
    (wd : D.WellFormed (width (Select.packet A l).w)) :
    ∃ G : RawCircuit, G.WellFormed (width (Select.packet A l).w) ∧
      G.length ≤ C.length+D.length+1 ∧
      (∀ w : Bits, w.length=width (Select.packet A l).w →
        Binary.observe G w=(Binary.observe C w || Binary.observe D w)) ∧
      (Crossing.Full (Shore.page A l) G.encode ↔ test (Select.packet A l) C D x y) := by
  obtain ⟨G,wf,len,read⟩ := CoastlineQ.Quant.Raw.disjunction wc wd
  refine ⟨G,wf,len,read,?_⟩
  have h := ShoreGuard.native A l G (output C D Bool.or) wf
    (fun w m => (congrArg (fun bit => bit=true) (read w m)).to_iff)
  exact h.trans ((coverage real one other Bool.or).trans (and_iff_right rfl))

theorem return_to_cube (P : Pairs p n) (f : Slot E → Input n) (e : Corner ↪ Slot E)
    (source : Press.SourceTest R) (valid : p∈Shore.dom) (inj : Function.Injective f)
    (one : Fault p a x) {ok : Prop} (law : Crossing.Full p b ↔ ok) :
    (Press.twist P (R (Complexity.pair p b)) f e ↔ ¬ok) ∧
    (¬ok → ∀ lock, Press.cube P (R (Complexity.pair p b)) f e lock =
        Press.cube P (R (Complexity.pair p a)) f e lock) ∧
    (ok → Crossing.Full p b ∧ (b.length≤p.length^3 → p∈Shore.Q)) := by
  have old : ¬Crossing.Full p a := fun full =>
    (one.2.2 x one.2.1).mpr rfl (full.2 x one.2.1)
  have eq := (Press.same_candidate P f e source valid inj b).2.1
  exact ⟨eq.trans (not_congr law),
    fun fail => equal_panels P f e source valid inj (mt law.mp fail) old,
    fun pass => ⟨law.mpr pass,fun cheap => (Shore.original p).mpr
      ⟨valid,b,cheap,(law.mpr pass).2⟩⟩⟩

end
end FinalWeave.Borrow
#print axioms FinalWeave.Borrow.equal_panels
#print axioms FinalWeave.Borrow.compiled
#print axioms FinalWeave.Borrow.return_to_cube
