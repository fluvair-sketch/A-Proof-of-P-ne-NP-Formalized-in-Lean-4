import FWWeftEnd

/-! The original time cuts separate all masks, and hence determine
    the four-corner answer for any fixed gate. The formulas use no
    assumption that a procedure has already paid to see all cuts. -/
namespace FinalWeave.LoopClock
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open Pairs (Input)
open Paid (Vec)
open StopParity (part)
open scoped Classical
noncomputable section
variable {E j l : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} (r : Record q A l B)

theorem difference (x : Vec E) (i : Slot E) :
    part (Press.opened r (r.clock i+1)) x -
      part (Press.opened r (r.clock i+2)) x = x i := by
  obtain ⟨step,off⟩ := Press.one_step r i
  rw [step,part,part,Finset.sum_insert off,add_sub_cancel_right]

def decode (history : ℕ → Mask.F) : Vec E :=
  fun i => history (r.clock i+1) - history (r.clock i+2)

theorem restores (x : Vec E) :
    decode r (fun t => part (Press.opened r t) x) = x :=
  funext (difference r x)

theorem separate (x y : Vec E)
    (all : ∀ t, part (Press.opened r t) x=part (Press.opened r t) y) : x=y :=
  (restores r x).symm.trans ((congrArg (decode r) (funext all)).trans (restores r y))

theorem adjacent (x y : Vec E) (i : Slot E) (ne : x i≠y i) :
    part (Press.opened r (r.clock i+1)) x ≠ part (Press.opened r (r.clock i+1)) y ∨
    part (Press.opened r (r.clock i+2)) x ≠ part (Press.opened r (r.clock i+2)) y := by
  by_contra! h
  apply ne
  rw [←difference r x i,←difference r y i,h.1,h.2]

theorem change (x y : Vec E) (ne : x≠y) :
    ∃ t, part (Press.opened r t) x ≠ part (Press.opened r t) y := by
  by_contra! all
  exact ne (separate r x y all)

variable (e : Input E ≃ Slot E) (d : Bits → Bits → Bool) (i k : Input E)

def gate (history : ℕ → Mask.F) : Bool :=
  decide (Mask.value e d i k (decode r history) ≠ 0)

theorem answer (x y : Input E) :
    gate r e d i k (fun t => part (Press.opened r t) (Mask.pair e x y)) =
      Angle.square d i k x y := by
  rw [gate,restores,Mask.recorded]

theorem value_change (x y : Vec E) (ne : Mask.value e d i k x ≠ Mask.value e d i k y) :
    ∃ t, part (Press.opened r t) x ≠ part (Press.opened r t) y :=
  change r x y (fun eq => ne (congrArg (Mask.value e d i k) eq))

theorem pair_change (x y u v : Input E)
    (ne : Angle.square d i k x y ≠ Angle.square d i k u v) :
    ∃ t, part (Press.opened r t) (Mask.pair e x y) ≠
         part (Press.opened r t) (Mask.pair e u v) := by
  by_contra! all
  apply ne
  rw [←answer r e d i k x y,←answer r e d i k u v,funext all]

theorem probe_change (x y u v : Input E)
    (ne : Angle.square d i k x y ≠ Angle.square d i k u v) :
    ∃ t, SquareMask.probe r (e x,e y) t ≠ SquareMask.probe r (e u,e v) t := by
  obtain ⟨t,diff⟩ := pair_change r e d i k x y u v ne
  refine ⟨t,fun eq => diff ?_⟩
  rw [Mask.pair,Mask.pair,StopParity.cmp,StopParity.cmp]
  exact congrArg Mask.bit eq

end
end FinalWeave.LoopClock
#print axioms FinalWeave.LoopClock.difference
#print axioms FinalWeave.LoopClock.separate
#print axioms FinalWeave.LoopClock.adjacent
#print axioms FinalWeave.LoopClock.answer
#print axioms FinalWeave.LoopClock.value_change
#print axioms FinalWeave.LoopClock.pair_change
#print axioms FinalWeave.LoopClock.probe_change
