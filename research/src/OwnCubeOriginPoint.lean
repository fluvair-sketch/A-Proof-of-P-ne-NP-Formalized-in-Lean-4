import OwnCubeOriginIncoming

/-! An earlier rewind has a unique physical control state.
Both selected work addresses are inside the paid observation
radius because each is visited before the clipping horizon.
This pins the serialization of the one failed native row. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open Slice
open NativeJoin (prior Old)
variable {k t s u i j R : ℕ} (A : TM k) (x : Qualified A)
    {C G : RawCircuit} {f y z : Cfg 1 (machine A).toTM.Q}
    {m : Meta (machine A).toTM.Q} {a : Addr} {v : Old} {r : Bits}

def exactAt (s : ℕ) (z : Cfg 1 (machine A).toTM.Q) (a : Addr) (r : Bits) :=
  let P := packet A x
  decodeTrialBits (k:=2) P.w P.state r =
    some (.closure s (viewMeta z) a (fun l => viewCell z (extendAddr (viewMeta z) a l)))

theorem stage (e : EndAt A x t R f C)
    (path : (machine A).toTM.reachesIn u (packet A x).cfg y) (le : u≤t) :
    (y.work 0).head≤R := by
  have bound := e.small u le
  rw [show Motion.frame (machine A).toTM (packet A x).cfg u=y from Elevator.Third.sim _ path] at bound
  exact bound.2.1

set_option maxHeartbeats 900000 in
theorem pinned (e : EndAt A x t R f C) (le : s≤t)
    (pre : (machine A).toTM.reachesIn s (packet A x).cfg z)
    (faithful : ∀ m, Motion.same (Physical.model A) m (viewMeta z) → m=viewMeta z)
    (room : ∀ h, index (a h)≤R)
    (dec : decodeTrialBits (k:=2) (packet A x).w (packet A x).state r=some (.closure s m a v))
    (on : Staged.active (packet A x) s m a v) (old : prior (inv (packet A x) C) s m a v=true) :
    exactAt A x s z a r := by
  obtain ⟨target,head⟩ := Early.oldFits dec
  have data := (e.exactRead _ _ _ _ target).mp
    (NativeJoin.prior_at old Sum.inl (fun _ _ k => k) ((distinctB_correct _).mp on.2.2.1))
  have read := (e.exactRead _ _ _ _ head).mp (NativeJoin.heads_available old)
  have right := data.1.2
  have now : Motion.frame (machine A).toTM (packet A x).cfg s=z := Elevator.Third.sim _ pre
  change Motion.same (Physical.model A) m
    (viewMeta (Motion.frame (machine A).toTM (packet A x).cfg s)) at right
  rw [now] at right
  have same := faithful m right
  have limit := e.small s le
  rw [now] at limit
  have ink : v=(fun l => viewCell z (extendAddr (viewMeta z) a l)) := by
    funext l
    cases l with
    | inl h =>
      have ok : v (.inl h)=viewCell (Motion.frame (machine A).toTM (packet A x).cfg s) (a h) :=
        data.2 h ((Motion.member _).mpr (room h))
      rw [now] at ok
      exact ok
    | inr b =>
      cases b
      · have hit : v (.inr false)=viewCell (Motion.frame (machine A).toTM (packet A x).cfg s) (.work m.workHead) :=
          read.2 0 ((Motion.member _).mpr (right.2.2.1.trans_le limit.2.1))
        rw [now,same] at hit
        exact hit
      have hit : v (.inr true)=viewCell (Motion.frame (machine A).toTM (packet A x).cfg s) (.out m.outHead) :=
        read.2 1 ((Motion.member _).mpr (right.2.2.2.trans_le limit.2.2))
      rw [now,same] at hit
      exact hit
  rw [same,ink] at dec
  exact dec

theorem unique (low : Slice.original A x G)
    (one : ∀ r, ¬clears (packet A x).D (packet A x).w (packet A x).d
      (packet A x).cfg (packet A x).state G r → exactAt A x s z a r) :
    ∃ r, Slice.Only A x r G ∧ exactAt A x s z a r := by
  obtain ⟨r,w,bad⟩ := Slice.failure A x G low
  have exactRow := one r (mt (Slice.worker A x G r).mpr bad)
  refine ⟨r,⟨low,w,fun l => ⟨fun fail => ?_,fun eq => eq.symm ▸ bad⟩⟩,exactRow⟩
  exact Slice.Code.inject (state:=(packet A x).state) (Slice.Code.native (D:=machine A))
    (one l (mt (Slice.worker A x G l).mpr fail)) exactRow

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.stage
#print axioms CoastlineQ.Own.Cube.OriginCut.pinned
#print axioms CoastlineQ.Own.Cube.OriginCut.unique
