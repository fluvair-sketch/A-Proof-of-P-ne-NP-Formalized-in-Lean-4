import OwnPhysical
import OwnFinishBound

/-! Stop on a genuine RUN boundary after any positive source prefix.
The fused entry executed the first replay step. The replay halt and
the entire verdict writer are still ahead, even when the simulated
source state is already its own halt. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
noncomputable section

variable {j : ℕ} (A : TM j) (x : Qualified A) {t : ℕ} {cf : Cfg j A.Q}

def stopAt (t : ℕ) := Enter.delay A x + (macroPos (j+1) t - 1)

theorem exact_prefix (p : A.reachesIn t (A.initCfg ((family A).packet x)) cf) (pos : 0<t) :
    t^2 ≤ stopAt A x t ∧ stopAt A x t ≤ Charge.steps j (length A x) t ∧
    ∃ d, (machine A).toTM.reachesIn (stopAt A x t) (packet A x).cfg d ∧
      d.state≠(machine A).toTM.qhalt ∧
      Motion.changes (Physical.model A) (packet A x).cfg (stopAt A x t) ≤
        Charge.span j (length A x) t ∧
      Motion.radius (machine A).toTM (packet A x).cfg (stopAt A x t)
        (Charge.span j (length A x) t) := by
  let N := (packetReplayTM A).toNTM
  let L := MotionLift.replay A
  let V : Motion.Model (packedPacketReplayTM A) := Predict.predictor N
  let Z := Enter.beginReplay A x
  let n := length A x
  let R := Charge.mid j n t
  obtain ⟨y,real,_,count,room⟩ := MacroPath.transport N (Nat.succ_pos _)
    (Macro.price N (Nat.succ_pos _)) (Begin.corr A x) (Begin.source A x p).1 (Begin.room A x)
  have clock : MacroPath.duration (j+1) 0 t = macroPos (j+1) t := by
    simpa only [macroPos,Nat.zero_add] using MacroPath.positions (j+1) 0 t
  have cap := MacroPath.length_bound (j+1) 0 t
  rw [clock,Nat.zero_add] at cap room
  rw [clock] at real count
  have long : t^2+1 ≤ macroPos (j+1) t := by
    rw [Finish.macro_formula]
    have growing := Nat.le_mul_of_pos_left (t^2) (by omega : 0<6*(j+1))
    omega
  obtain ⟨v,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : macroPos (j+1) t≠0)
  rw [e] at real count room cap long
  change (packedPacketReplayTM A).reachesIn (v+1) Z y at real
  change Motion.changes V Z (v+1) ≤ Charge.count j t at count
  change Motion.radius (packedPacketReplayTM A) Z (v+1) R at room
  obtain ⟨z,step,prior⟩ := Enter.first A x
  have rest : (packedPacketReplayTM A).reachesIn v z y := by
    cases real with
    | step move run =>
      rw [step] at move
      obtain rfl := Option.some.inj move
      exact run
  have first : (packedPacketReplayTM A).reachesIn 1 Z z := .step step .zero
  rw [Nat.add_comm v 1,Motion.spent first V v] at count
  rw [Nat.add_comm v 1] at room
  have mid := L.transport rest
  have inside := (L.radius rest R).mpr (Motion.truncate first room)
  have nil : (machine A).toTM.reachesIn 0 (L.embed y) (L.embed y) := .zero
  obtain ⟨path,events,area⟩ := Motion.joined prior mid nil (Size.initial A x) inside (Physical.model A)
  have scan : Motion.changes (Physical.model A) (L.embed z) v ≤ Charge.count j t := by
    rw [show Physical.model A=L.lift V from rfl,L.changes V rest]
    omega
  obtain ⟨price,short,range⟩ := Charge.estimate (j:=j) (n:=n) (t:=t) (s:=v) (b:=0)
    (Enter.budget A x) cap scan (Nat.zero_le _)
  have exactTime : stopAt A x t = Enter.delay A x+(v+0) := by
    rw [stopAt,e]
    omega
  rw [exactTime]
  exact ⟨by omega,price,L.embed y,path,MotionLift.replay_live A y.state,
    events.trans short,Motion.enlarge area range⟩

theorem prefix_run (p : A.reachesIn t (A.initCfg ((family A).packet x)) cf) (pos : 0<t) :
    ∃ T, t^2≤T ∧ T≤Charge.steps j (length A x) t ∧
      ∃ d, (machine A).toTM.reachesIn T (packet A x).cfg d ∧
        d.state≠(machine A).toTM.qhalt ∧
        Motion.changes (Physical.model A) (packet A x).cfg T≤Charge.span j (length A x) t ∧
        Motion.radius (machine A).toTM (packet A x).cfg T (Charge.span j (length A x) t) :=
  ⟨stopAt A x t,exact_prefix A x p pos⟩

theorem any_prefix (p : A.reachesIn t (A.initCfg ((family A).packet x)) cf) (pos : 0<t)
    (r : ℕ) (l : r≤t^2) :
    ∃ d, (machine A).toTM.reachesIn r (packet A x).cfg d ∧
      d.state≠(machine A).toTM.qhalt ∧
      Motion.changes (Physical.model A) (packet A x).cfg r≤Charge.span j (length A x) t ∧
      Motion.radius (machine A).toTM (packet A x).cfg r (Charge.span j (length A x) t) := by
  obtain ⟨T,lower,_,f,path,live,price,room⟩ := prefix_run A x p pos
  have prior := l.trans lower
  obtain ⟨d,pre,post⟩ := TM.reachesIn_prefix_internal path prior
  refine ⟨d,pre,?_,?_,fun i hi => room i (hi.trans prior)⟩
  · intro halt
    have small : T-r≤0 := (machine A).toTM.reachesIn_le_halt post .zero halt
    rw [Nat.eq_zero_of_le_zero small] at post
    have same := TM.reachesIn_zero_iff.mp post
    exact live (same ▸ halt)
  · have cut := Motion.split (Physical.model A) (packet A x).cfg r (T-r)
    rw [Nat.add_sub_of_le prior] at cut
    exact (Nat.le_add_right _ _).trans (cut.symm.trans_le price)

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.exact_prefix
#print axioms CoastlineQ.Own.Slice.prefix_run
#print axioms CoastlineQ.Own.Slice.any_prefix
