import OwnCharge
import OwnSegments
import OwnBegin
import OwnExit

/-! Follow a single source computation through the actual fused
entry, replay, and finalizer on the *same* qualified packet. The
possibly quadratic duration and the linear predicted exceptions
are separate numerical conclusions. -/
namespace CoastlineQ.Own.Physical
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {j t : ℕ} (A : TM j) (x : Qualified A) {cf : Cfg j A.Q}

def model : Motion.Model (machine A).toTM :=
  (MotionLift.replay A).lift (Predict.predictor (packetReplayTM A).toNTM)

theorem correct : Motion.Correct (model A) :=
  (MotionLift.replay A).correct (Predict.correct _)

theorem marked : Motion.marked (M:=(machine A).toTM) (packet A x).cfg :=
  reachesIn_startInvariant (rawCompiler_checkpoint_run A (Shore.suffix x.val))
    (Tape.StartInvariant.init_ofBool _) (fun _ => Tape.StartInvariant.init_nil)
    Tape.StartInvariant.init_nil

theorem run (active : A.qstart≠A.qhalt)
    (p : A.reachesIn t (A.initCfg ((family A).packet x)) cf) (h : A.halted cf) :
    ∃ n, n≤Charge.steps j (length A x) t ∧
      ∃ d, (machine A).toTM.reachesIn n (packet A x).cfg d ∧ (machine A).toTM.halted d ∧
        Motion.changes (model A) (packet A x).cfg n≤Charge.span j (length A x) t ∧
        Motion.radius (machine A).toTM (packet A x).cfg n (Charge.span j (length A x) t) := by
  let N := (packetReplayTM A).toNTM
  let L := MotionLift.replay A
  let V : Motion.Model (packedPacketReplayTM A) := Predict.predictor N
  let Z := Enter.beginReplay A x
  let n := length A x
  let R := Charge.mid j n t
  obtain ⟨source,r,stop,input⟩ := Begin.sim A x p h
  obtain ⟨s,b,y,real,corr,k,room⟩ := MacroPath.simulate (packetReplayTM A) (Nat.succ_pos _)
    (Macro.price N (Nat.succ_pos _)) (Begin.corr A x) r (Begin.room A x)
  rw [Nat.zero_add] at b corr room
  have endState : y.state=SimQ.run N.qhalt :=
    corr.state.trans (congrArg SimQ.run stop)
  have pos : s≠0 := by
    intro e
    subst s
    have same : Z=y := TM.reachesIn_right_unique .zero real
    have bad := congrArg (fun q : Cfg 1 (SimQ (j+1) N.Q) => q.state) same
    have hit : SimQ.run (k:=j+1) N.qstart=SimQ.run N.qhalt := bad.trans endState
    exact active (Sum.inl.inj hit)
  have endInput : y.input.read≠Γ.start := by rw [corr.inputEq,input];exact Enter.read A x
  have start := Begin.fresh A x
  obtain ⟨_,hw,ho⟩ := reachesIn_startInvariant real start.1 start.2.1 start.2.2
  obtain ⟨u,cost,f,tail,halt⟩ := Exit.finish A y endState endInput (hw 0) ho corr.headLe
  have last : y.output.head≤R := (Motion.last real room).2.2
  have tailFee : u≤R+3*j+10 := by omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
  change (packedPacketReplayTM A).reachesIn (v+1) Z y at real
  change Motion.changes V Z (v+1)≤Charge.count j t at k
  change Motion.radius (packedPacketReplayTM A) Z (v+1) R at room
  obtain ⟨z,step,prior⟩ := Enter.first A x
  have rest : (packedPacketReplayTM A).reachesIn v z y := by
    cases real with
    | step g q =>
      rw [step] at g
      obtain rfl := Option.some.inj g
      exact q
  have first : (packedPacketReplayTM A).reachesIn 1 Z z := .step step .zero
  rw [Nat.add_comm v 1,Motion.spent first V v] at k
  rw [Nat.add_comm v 1] at room
  have mid := L.transport rest
  have inside := (L.radius rest R).mpr (Motion.truncate first room)
  obtain ⟨path,events,area⟩ := Motion.joined prior mid tail (Size.initial A x) inside (model A)
  have scan : Motion.changes (model A) (L.embed z) v≤Charge.count j t := by
    rw [show model A=L.lift V from rfl,L.changes V rest];omega
  obtain ⟨price,short,range⟩ :=
    Charge.estimate (j:=j) (n:=n) (t:=t) (s:=v) (Enter.budget A x) b scan tailFee
  exact ⟨_,price,f,path,halt,events.trans short,Motion.enlarge area range⟩

end
end CoastlineQ.Own.Physical
#print axioms CoastlineQ.Own.Physical.correct
#print axioms CoastlineQ.Own.Physical.run
