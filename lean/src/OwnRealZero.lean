import OwnRealZeroFixed

/-! The negative ballot uses the same physical timestamp as a positive
ballot. The compiler executes a real ZERO command at the high cell,
although this execution leaves the visible symbol unchanged. -/
namespace CoastlineQ.Own.RealZero
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (viewMeta)
open RealAuthor (sourceMachine whenAt cut stamp original simulated)
noncomputable section

variable {j t : ℕ}

private def high (N : NTM (j+1)) : SimQ (j+1) N.Q :=
  SimQ.scatter1 (N.qhalt,finalActions j,(.blank,.right),.stay,.zero,.start,
    Author.highSlot j,fun _ => false,fun _ => false,true,false)

private theorem high_write (N : NTM (j+1)) (i o : Γ) :
    ((NTM.singleTapeSim N).toTM.δ (high N) i (fun _ => Γ.zero) o).2.1 0=Γw.zero := by
  simp [NTM.toTM,NTM.singleTapeSim,high,simDelta,scatter1Step,Author.highSlot,finalActions,encSymW]

theorem fixed_write (B : TM j) (i o : Γ) :
    ((machine (sourceMachine B)).toTM.δ (fixed B) i (fun _ => Γ.zero) o).2.1 0=Γw.zero := by
  let A := sourceMachine B
  let N := (packetReplayTM A).toNTM
  let q := high N
  let L := MotionLift.replay A
  have live : q≠(packedPacketReplayTM A).qhalt := by
    change high N ≠ SimQ.halt
    simp [high,SimQ.scatter1,SimQ.halt]
  change ((machine A).toTM.δ (L.f q) i (fun _ => Γ.zero) o).2.1 0=Γw.zero
  rw [L.row q i Γ.zero o live]
  exact high_write N i o

private theorem paid {M : TM 1} {z : Cfg 1 M.Q} {p : ℕ}
    (live : z.state≠M.qhalt) (pos : 0<p) (head : (z.work 0).head=p)
    (write : (M.δ z.state z.input.read (fun _ => (z.work 0).read) z.output.read).2.1 0=Γw.zero) :
    ∃ z', M.step z=some z' ∧ (z'.work 0).cells p=Γ.zero := by
  obtain ⟨u,m⟩ : ∃ u, M.step z=some u := by
    rw [TM.step,ite_eq_right live]
    exact ⟨_,rfl⟩
  refine ⟨u,m,?_⟩
  have cell := (Coast.Native.exactLocalStep m rfl).2.2 (.work p)
  rw [show (u.work 0).cells p=_ from cell]
  change (if (z.work 0).head≠0 ∧ p=(z.work 0).head then
    (M.δ z.state z.input.read (fun _ => (z.work 0).read) z.output.read).2.1 0 |>.toΓ
    else (z.work 0).cells p)=Γ.zero
  rw [ite_eq_left (show (z.work 0).head≠0 ∧ p=(z.work 0).head by omega),write]
  rfl

private theorem join (A : TM j) (pad : ℕ) {m : ℕ} {y : Cfg 1 (packedPacketReplayTM A).Q}
    (free : (original A pad).read≠Γ.start)
    (path : (packedPacketReplayTM A).reachesIn
      (macroPos (j+1) m + (cut (j+1) m+(3*j+1)))
      (packedPacketStart A (original A pad) (Shore.page A pad)) y) :
    (machine A).toTM.reachesIn (whenAt A pad (m+1)) (Finish.checkpoint A pad)
      ((MotionLift.replay A).embed y) := by
  let v := macroPos (j+1) m+cut (j+1) m+3*j
  rw [show macroPos (j+1) m+(cut (j+1) m+(3*j+1))=v+1 by unfold v;omega] at path
  have clock : whenAt A pad (m+1) =
      (Shore.total A pad).length+(Shore.page A pad).length+8+v := by
    unfold whenAt stamp v cut verdictAddr
    rw [Nat.add_sub_cancel]
    omega
  rw [clock,MotionLift.replay_embed]
  exact (nativePackedCompilerTM A).descOfTM_reachesIn
    (Enter.splice A (original A pad) (Shore.total A pad) (Shore.page A pad) free path)


variable (B : TM j) (pad : ℕ) {f : Cfg (j+2) (sourceMachine B).Q}

theorem fixed_author (large : 0<pad) (pos : 0<t)
    (r : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg (Shore.page (sourceMachine B) pad)) f)
    (halt : (sourceMachine B).halted f) (no : f.output.cells 1=Γ.zero) :
    ∃ z, (machine (sourceMachine B)).toTM.reachesIn
        (whenAt (sourceMachine B) pad t) (Finish.checkpoint (sourceMachine B) pad) z ∧
      z.state=fixed B ∧ (z.work 0).head=verdictAddr (j+2) ∧
      z.input.head=Park.origin (sourceMachine B) ∧ z.output.head=1 ∧ (z.work 0).read=Γ.zero ∧
      ((machine (sourceMachine B)).toTM.δ z.state z.input.read
        (fun _ => (z.work 0).read) z.output.read).2.1 0=Γw.zero ∧
      ∃ z', (machine (sourceMachine B)).toTM.step z=some z' ∧
        (z'.work 0).cells (verdictAddr (j+2))=Γ.zero := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨u,pre,_,old⟩ := last B r halt no
  have enough := positive B pre old
  let A := sourceMachine B
  let i := original A pad
  have hi : i.StartInvariant := Tape.StartInvariant.init_ofBool
    (encodeDesc (machine A) ++ Shore.suffix pad)
  have free : i.read≠Γ.start := hi.read_ne_start (Nat.succ_pos _)
  obtain ⟨v,before,corr⟩ := RealAuthor.boundary A i _ hi free pre
  let c := simulated A pad u
  have live : c.state≠(packetReplayTM A).toNTM.qhalt := old.live
  have work : c.work (Fin.last (j+2))=u.output := A.retargetCfg_work_last u
  have orig := (reachesIn_startInvariant pre (Tape.StartInvariant.init_ofBool _)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil).1
  obtain ⟨y,after,here,inp,out,head,zero⟩ := RealAuthor.seek (packetReplayTM A).toNTM c corr live enough
    (by rw [work];exact old.parked) (by rw [work];exact old.old) free orig
  have full := (packedPacketReplayTM A).reachesIn_trans before after
  let z := (MotionLift.replay A).embed y
  have state : z.state=fixed B :=
    (congrArg (MotionLift.replay A).f here).trans (fixed_state B pad large pre old)
  have origin : z.input.head=Park.origin A := by change y.input.head=_;rw [inp];rfl
  have home : u.input.head=0 := by
    by_contra ne
    exact orig.read_ne_start (by omega) old.marker
  have outHead : z.output.head=1 := by
    change y.output.head=1
    rw [out]
    change (transitionTape u.input).head=1
    rw [Visit.park_head _ orig,home]
    decide
  have read : (z.work 0).read=Γ.zero := zero
  have command : ((machine (sourceMachine B)).toTM.δ z.state z.input.read
      (fun _ => (z.work 0).read) z.output.read).2.1 0=Γw.zero := by
    rw [state,read]
    exact fixed_write B _ _
  exact ⟨z,join A pad free full,state,head,origin,outHead,read,command,
    paid (M:=(machine A).toTM) (z:=z) (MotionLift.replay_live A y.state)
      (by unfold verdictAddr;omega) head command⟩

theorem fixed_read (large : 0<pad) (pos : 0<t)
    (r : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg (Shore.page (sourceMachine B) pad)) f)
    (halt : (sourceMachine B).halted f) (no : f.output.cells 1=Γ.zero) :
    ∃ z, (machine (sourceMachine B)).toTM.reachesIn
      (whenAt (sourceMachine B) pad t) (Finish.checkpoint (sourceMachine B) pad) z ∧
      viewMeta z=fixed_meta B ∧ (z.work 0).read=Γ.zero ∧
      ((machine (sourceMachine B)).toTM.δ z.state z.input.read
        (fun _ => (z.work 0).read) z.output.read).2.1 0=Γw.zero ∧
      ∃ z', (machine (sourceMachine B)).toTM.step z=some z' ∧
        (z'.work 0).cells (verdictAddr (j+2))=Γ.zero := by
  obtain ⟨z,path,eq,w,i,o,rest⟩ := fixed_author B pad large pos r halt no
  exact ⟨z,path,by rw [viewMeta,eq,w,i,o];rfl,rest⟩

end
end CoastlineQ.Own.RealZero
#print axioms CoastlineQ.Own.RealZero.fixed_write
#print axioms CoastlineQ.Own.RealZero.fixed_author
#print axioms CoastlineQ.Own.RealZero.fixed_read
