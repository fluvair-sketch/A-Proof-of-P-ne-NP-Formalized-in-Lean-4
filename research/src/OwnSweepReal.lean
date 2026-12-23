import OwnSweepRealBack

/-! The same normalized publisher on every positive padding. At the
last source step every virtual head is strictly positive, so the
entire initial right-carry vector is false for either sign. -/
namespace CoastlineQ.Own.SweepReal
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (viewMeta)
open RealAuthor (sourceMachine simulated original whenAt)
noncomputable section

variable {j t : ℕ} (B : TM j) (pad : ℕ)

def ballot (B : TM j) (sign : Bool) :=
  if sign then RealAuthor.fixed B else RealZero.fixed B

private theorem prepared {sign : Bool} (large : 0<pad)
    {x : List Bool} {f : Cfg (j+2) (sourceMachine B).Q}
    (path : (sourceMachine B).reachesIn (t+1) ((sourceMachine B).initCfg x) f)
    (done : (sourceMachine B).halted f) (bit : f.output.cells 1=Γ.ofBool sign) :
    ∃ u, (sourceMachine B).reachesIn t ((sourceMachine B).initCfg x) u ∧
      u.state≠(sourceMachine B).qhalt ∧ u.input.read=Γ.start ∧
      u.output.head=1 ∧ (∀ i, 2≤(u.work i).head) ∧
      RealAuthor.state (sourceMachine B) pad u=ballot B sign := by
  cases sign with
  | false =>
    obtain ⟨u,pre,_,last⟩ := RealZero.last B path done bit
    exact ⟨u,pre,last.live,last.marker,last.parked,RealZero.vote_heads B pre last.vote,
      RealZero.fixed_state B pad large pre last⟩
  | true =>
    obtain ⟨u,pre,_,last⟩ := RealAuthor.last (sourceMachine B) (Publish.marked _)
      (Publish.clean _) path done bit
    exact ⟨u,pre,last.live,last.marker,last.parked,RealAuthor.vote_heads B pre last,
      RealAuthor.fixed_state B pad large pre last⟩

private theorem cleared {sign : Bool} {x : List Bool} {u : Cfg (j+2) (sourceMachine B).Q}
    (pre : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg x) u)
    (one : u.output.head=1) (far : ∀ i, 2≤(u.work i).head)
    (value : RealAuthor.state (sourceMachine B) pad u = ballot B sign) :
    stored (packetReplayTM (sourceMachine B)).toNTM (simulated (sourceMachine B) pad u) =
      inner B sign := by
  let A := sourceMachine B
  obtain ⟨_,work,out⟩ := reachesIn_startInvariant pre (Tape.StartInvariant.init_ofBool _)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil
  have off (i : Fin (j+2+1)) : ((simulated A pad u).work i).read≠Γ.start := by
    change ((A.retargetCfg u).work i).read≠Γ.start
    by_cases valid : i.val < j+2
    · rw [A.retargetCfg_work_lt u i valid]
      exact (work _).read_ne_start (le_trans (by decide : 1≤2) (far _))
    have eq : i = Fin.last (j+2) := Fin.ext (by rw [Fin.val_last];omega)
    rw [eq,A.retargetCfg_work_last]
    exact out.read_ne_start one.ge
  refine (stored_clear (packetReplayTM A).toNTM (simulated A pad u) off).trans ?_
  cases sign
  · have hit := (MotionLift.replay A).inj (show RealAuthor.state A pad u = RealZero.fixed B from value)
    have folded := congrArg (unflag (k:=j+2+1) (Q:=(packetReplayTM A).toNTM.Q)) hit
    exact folded
  · have hit := (MotionLift.replay A).inj (show RealAuthor.state A pad u = RealAuthor.fixed B from value)
    have folded := congrArg (unflag (k:=j+2+1) (Q:=(packetReplayTM A).toNTM.Q)) hit
    exact folded

theorem time (d n b m h : ℕ) (bound : h≤3*(d+1)*m) :
    RealAuthor.stamp d n b (m+1) - (3*d+2) - h =
      b+n+8+(macroPos (d+1) m + (offset (d+1) m h-1)) := by
  unfold RealAuthor.stamp offset verdictAddr
  rw [Nat.add_sub_cancel,Gather.end_cell]
  omega

/-- In addition to the common control, retain the full block
encoding of the true predecessor's writable tapes. -/
theorem survey {sign : Bool} (large : 0<pad) (pos : 0<t)
    {f : Cfg (j+2) (sourceMachine B).Q}
    (r : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg (Shore.page (sourceMachine B) pad)) f)
    (halt : (sourceMachine B).halted f) (bit : f.output.cells 1=Γ.ofBool sign)
    (h : ℕ) (bound : h≤3*(j+2+1)*(t-1)) :
    ∃ z, (machine (sourceMachine B)).toTM.reachesIn
      (whenAt (sourceMachine B) pad t - (3*(j+2)+2) - h)
      (Finish.checkpoint (sourceMachine B) pad) z ∧
      viewMeta z = ⟨ctrl B sign,Park.origin (sourceMachine B),h,1⟩ ∧
      ∃ u, (sourceMachine B).reachesIn (t-1)
        ((sourceMachine B).initCfg (Shore.page (sourceMachine B) pad)) u ∧
        SimInvAt (j+2+1) (z.work 0) ((sourceMachine B).retargetCfg u).work (t-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change h≤3*(j+2+1)*m at bound
  obtain ⟨u,pre,active,mark,one,far,vote⟩ := prepared B pad large r halt bit
  let A := sourceMachine B
  let i := original A pad
  have hi : i.StartInvariant := Tape.StartInvariant.init_ofBool
    (encodeDesc (machine A) ++ Shore.suffix pad)
  have free : i.read≠Γ.start := hi.read_ne_start (Nat.succ_pos _)
  obtain ⟨z,prior,corr⟩ := RealAuthor.boundary A i _ hi free pre
  let N := (packetReplayTM A).toNTM
  let c := simulated A pad u
  have go : c.state≠N.qhalt := active
  obtain ⟨y,back,st,inp,out,head,cells⟩ := rewind N corr go h bound
  have state : y.state=inner B sign := st.trans (cleared B pad pre one far vote)
  have ih : y.input.head=Park.origin A := by
    have same : y.input=i := inp.trans (transitionInput_eq_self free)
    rw [same]
    rfl
  have wf := (reachesIn_startInvariant pre (Tape.StartInvariant.init_ofBool _)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil).1
  have home : u.input.head=0 := by
    by_contra bad
    exact wf.read_ne_start (by omega) mark
  have oh : y.output.head=1 := by
    rw [out]
    change (transitionTape u.input).head=1
    rw [Visit.park_head _ wf,home]
    decide
  let L := MotionLift.replay A
  let duration := macroPos (j+2+1) m + (offset (j+2+1) m h-1)
  have all := (packedPacketReplayTM A).reachesIn_trans prior back
  have sum : macroPos (j+2+1) m+offset (j+2+1) m h=duration+1 := by
    unfold duration offset
    omega
  rw [sum] at all
  have path : (machine A).toTM.reachesIn
      (whenAt A pad (m+1)-(3*(j+2)+2)-h) (Finish.checkpoint A pad) (L.embed y) := by
    unfold whenAt
    rw [time _ _ _ _ _ bound]
    exact (nativePackedCompilerTM A).descOfTM_reachesIn
      (Enter.splice A i (Shore.total A pad) (Shore.page A pad) free all)
  refine ⟨L.embed y,path,?_,u,pre,?_⟩
  · change (⟨L.f y.state,y.input.head,(y.work 0).head,y.output.head⟩ :
      Coast.Native.Meta (machine A).toTM.Q) = _
    rw [state,ih,head,oh]
    rfl
  · exact corr.inv.cells_congr cells

theorem frame {sign : Bool} (large : 0<pad) (pos : 0<t)
    {f : Cfg (j+2) (sourceMachine B).Q}
    (r : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg (Shore.page (sourceMachine B) pad)) f)
    (halt : (sourceMachine B).halted f) (bit : f.output.cells 1=Γ.ofBool sign)
    (h : ℕ) (bound : h≤3*(j+2+1)*(t-1)) :
    ∃ z, (machine (sourceMachine B)).toTM.reachesIn
      (whenAt (sourceMachine B) pad t - (3*(j+2)+2) - h)
      (Finish.checkpoint (sourceMachine B) pad) z ∧
      viewMeta z = ⟨ctrl B sign,Park.origin (sourceMachine B),h,1⟩ := by
  obtain ⟨z,path,eq,_⟩ := survey B pad large pos r halt bit h bound
  exact ⟨z,path,eq⟩

end
end CoastlineQ.Own.SweepReal
#print axioms CoastlineQ.Own.SweepReal.time
#print axioms CoastlineQ.Own.SweepReal.survey
#print axioms CoastlineQ.Own.SweepReal.frame
