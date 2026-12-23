import OwnCubeOriginPoint
import OwnCubeOriginGrid

/-! Choose an earlier transition, a later visit to work j and a
still later visit to work i. There is exactly one failed KEEP
under the original verifier. The auxiliary circuit for the
undelayed gate is used in the proof, not appended to the code. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open Slice
variable {k t s u i j : ℕ} (A : TM k) (x : Qualified A)
    {f y z : Cfg 1 (machine A).toTM.Q} {cf : Cfg k A.Q}

def Point (s : ℕ) (a : Addr) (r : Bits) :=
  ∃ z G, (machine A).toTM.reachesIn s (packet A x).cfg z ∧
    Slice.Only A x r G ∧ exactAt A x s z a r

set_option maxHeartbeats 1200000 in
theorem triple (bank : Paid A x t) (start : s<u) (order : u<t)
    (pre : (machine A).toTM.reachesIn s (packet A x).cfg z)
    (faithful : ∀ m, Motion.same (Physical.model A) m (viewMeta z) → m=viewMeta z)
    (early : (machine A).toTM.reachesIn u (packet A x).cfg y)
    (late : (machine A).toTM.reachesIn t (packet A x).cfg f)
    (fst : (y.work 0).head=j) (snd : (f.work 0).head=i) (ne : i≠j) :
    ∃ r, Point A x s (slot i j) r := by
  obtain ⟨R,d,C,e,charge⟩ := bank
  have eq := TM.reachesIn_right_unique late e.path
  subst d
  have time := Size.clock A x
  have limit : (packet A x).d<2^(packet A x).w := by have := Size.spare A x;omega
  have first := current A x e early fst
  obtain ⟨D,_,_,dyn⟩ := OriginCut.compile (packet A x) C e.wf i j u
  obtain ⟨G,wf,sz,mask⟩ := delayed (packet A x) C e.wf (by omega) i j u s
  have wi : i≤R := snd.symm.trans_le (stage A x e late le_rfl)
  have wj : j≤R := fst.symm.trans_le (stage A x e early order.le)
  have fits (h) : index (slot i j h)≤R := by
    fin_cases h
    · exact wi
    exact wj
  have fixed (r) (miss : ¬clears (packet A x).D (packet A x).w (packet A x).d
      (packet A x).cfg (packet A x).state G r) : exactAt A x s z (slot i j) r := by
    have step : ¬clears (packet A x).D (packet A x).w (packet A x).d
        (packet A x).cfg (packet A x).state C r →
        ∃ b m a v, decodeTrialBits (k:=2) (packet A x).w (packet A x).state r=
          some (.closure b m a v) ∧ u<b ∧ m.workHead=i := by
      intro fail
      obtain ⟨m,a,v,dec,_,same,_⟩ :=
        (Slice.boundary_iff A x e r).mp (mt (Slice.worker A x C r).mp fail)
      exact ⟨t,m,a,v,dec,order,same.2.2.1.trans snd⟩
    obtain ⟨m,v,dec,on,old⟩ := incoming mask dyn ne start first limit step miss
    exact pinned A x e (start.trans order).le pre faithful fits dec on old
  obtain ⟨r,one,dec⟩ := OriginCut.unique A x (charge G wf sz) fixed
  exact ⟨r,z,G,pre,one,dec⟩

theorem independent (large : 2≤t)
    (source : A.reachesIn t (A.initCfg ((family A).packet x)) cf)
    (prep : ∀ r≤stopAt A x t, Paid A x r)
    (past : s∈returnTimes A x (t-1)) (a : Index t) :
    ∃ r, Point A x s (cell a) r := by
  let i := a.1.val
  let j := t+a.2.val
  have lt : i<j := by unfold i j;omega
  have limit : j≤3*(k+1)*(t-1) := by
    have high := Nat.mul_le_mul_right (t-1) (show 3≤3*(k+1) by omega)
    unfold j
    omega
  obtain ⟨_,path,_⟩ := TM.reachesIn_prefix_internal source (Nat.sub_le t 1)
  obtain ⟨before,z,pre,faithful,_⟩ := Slice.return_mem A x path past
  obtain ⟨y,pathY,_,_,headY,_⟩ := return_frame A x source (by omega : 0<t-1)
    (by omega) j limit
  obtain ⟨f,pathF,_,_,headF,_⟩ := return_frame A x source (by omega : 0<t-1)
    (by omega) i (lt.le.trans limit)
  have order : atTime A x (t-1) j < atTime A x (t-1) i := by
    unfold atTime SweepReal.offset
    omega
  have endAt := (bounds A x (t-1) i).2
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at endAt
  exact triple A x (prep _ endAt.le) (before.trans_le (bounds A x _ j).1)
    order pre faithful pathY pathF headY headF lt.ne

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.triple
#print axioms CoastlineQ.Own.Cube.OriginCut.independent
