import OwnSlicePrefix
import OwnSelectProofCode
import OwnRealAuthorData

/-! Physical prefix bounds for the raw checkpoint at every padding length.
    Only a positive source execution is required. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
noncomputable section

variable {j : ℕ} (A : TM j) (pad : ℕ)

theorem marked : Motion.marked (M:=(machine A).toTM) (Select.packet A pad).cfg :=
  reachesIn_startInvariant (rawCompiler_checkpoint_run A (Shore.suffix pad))
    (Tape.StartInvariant.init_ofBool _) (fun _ => Tape.StartInvariant.init_nil)
    Tape.StartInvariant.init_nil

theorem initial :
    Coast.Native.metaAtMost ((Shore.page A pad).length+1)
      (Coast.Native.viewMeta (Select.packet A pad).cfg) := by
  have radius : compactPacketRadius 2 (encodeDesc (machine A)) (Shore.total A pad) =
      (Shore.page A pad).length + 1 :=
    (Coast.Native.original_width (total:=Shore.total A pad) _ (Coast.Native.room (machine A))).1
  rw [←radius]
  exact fixedNativeRadius_heads A 2 (Shore.suffix pad)

theorem away : (Select.packet A pad).cfg.input.read ≠ Γ.start :=
  (marked A pad).1.read_ne_start (Nat.succ_pos _)

abbrev beginReplay :=
  packedPacketStart A (Select.packet A pad).cfg.input (Shore.page A pad)

def delay := (Shore.total A pad).length+(Shore.page A pad).length+8
def stopAt (t : ℕ) := delay A pad + (macroPos (j+1) t - 1)

private theorem budget : delay A pad ≤ 2*(Shore.page A pad).length+6 := by
  have size : (Shore.page A pad).length =
      2*(encodeDesc (machine A)).length+2+(Shore.total A pad).length := pair_length _ _
  unfold delay
  omega

theorem path {t : ℕ} {z : Cfg 1 (packedPacketReplayTM A).Q}
    (run : (packedPacketReplayTM A).reachesIn (t+1) (beginReplay A pad) z) :
    (machine A).toTM.reachesIn (delay A pad+t) (Select.packet A pad).cfg
      ((MotionLift.replay A).embed z) := by
  rw [MotionLift.replay_embed]
  exact (nativePackedCompilerTM A).descOfTM_reachesIn
    (Enter.splice A (Select.packet A pad).cfg.input (Shore.total A pad) (Shore.page A pad)
      (away A pad) run)

private theorem origin :
    Corr (packetReplayTM A).toNTM 0 (beginReplay A pad)
      (packetReplayCfg A (Select.packet A pad).cfg.input
        (A.retargetCfg (A.initCfg (Shore.page A pad)))) := by
  obtain ⟨z,run,h⟩ := RealAuthor.boundary A (Select.packet A pad).cfg.input (Shore.page A pad)
    (marked A pad).1 (away A pad) (t:=0) .zero
  have e : beginReplay A pad = z := TM.reachesIn_zero_iff.mp run
  rw [e]
  exact h

variable {t : ℕ} {cf : Cfg j A.Q}

theorem exact_prefix (p : A.reachesIn t (A.initCfg (Shore.page A pad)) cf) (pos : 0<t) :
    t^2 ≤ stopAt A pad t ∧ stopAt A pad t ≤ Charge.steps j (Shore.page A pad).length t ∧
    ∃ d, (machine A).toTM.reachesIn (stopAt A pad t) (Select.packet A pad).cfg d ∧
      d.state≠(machine A).toTM.qhalt ∧
      Motion.changes (Physical.model A) (Select.packet A pad).cfg (stopAt A pad t) ≤
        Charge.span j (Shore.page A pad).length t ∧
      Motion.radius (machine A).toTM (Select.packet A pad).cfg (stopAt A pad t)
        (Charge.span j (Shore.page A pad).length t) := by
  let N := (packetReplayTM A).toNTM
  let L := MotionLift.replay A
  let V : Motion.Model (packedPacketReplayTM A) := Predict.predictor N
  let Z := beginReplay A pad
  let n := (Shore.page A pad).length
  let R := Charge.mid j n t
  have source := packet_replay_from_source A (Select.packet A pad).cfg.input (away A pad)
    (Tape.StartInvariant.init_ofBool (Shore.page A pad)) p
  have fresh : Coast.Native.metaAtMost (n+1) (Coast.Native.viewMeta Z) :=
    ⟨(initial A pad).1,Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨y,real,_,count,room⟩ := MacroPath.transport (B:=n+1) N (Nat.succ_pos _)
    (Macro.price N (Nat.succ_pos _)) (origin A pad) source.1 fresh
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
  obtain ⟨z,step,rest⟩ := TM.reachesIn_succ_iff.mp real
  have prior := path A pad (z:=z) (t:=0) (.step step .zero)
  have first : (packedPacketReplayTM A).reachesIn 1 Z z := .step step .zero
  rw [Nat.add_comm v 1,Motion.spent first V v] at count
  rw [Nat.add_comm v 1] at room
  have mid := L.transport rest
  have inside := (L.radius rest R).mpr (Motion.truncate first room)
  have nil : (machine A).toTM.reachesIn 0 (L.embed y) (L.embed y) := .zero
  obtain ⟨path,events,area⟩ := Motion.joined prior mid nil (initial A pad) inside (Physical.model A)
  have scan : Motion.changes (Physical.model A) (L.embed z) v ≤ Charge.count j t := by
    rw [show Physical.model A=L.lift V from rfl,L.changes V rest]
    omega
  obtain ⟨price,short,range⟩ := Charge.estimate (j:=j) (n:=n) (t:=t) (s:=v) (b:=0)
    (budget A pad) cap scan (Nat.zero_le _)
  have exactTime : stopAt A pad t = delay A pad+(v+0) := by
    rw [stopAt,e]
    omega
  rw [exactTime]
  exact ⟨by omega,price,L.embed y,path,MotionLift.replay_live A y.state,
    events.trans short,Motion.enlarge area range⟩

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.marked
#print axioms CoastlineQ.Own.Bare.initial
#print axioms CoastlineQ.Own.Bare.exact_prefix
