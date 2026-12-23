import OwnRealAuthorStage

/-! A genuine accepting source run synchronizes a physical old ZERO
and a raw transition writing ONE. This frame precedes the verdict
reader and is reached from the unqualified compiler checkpoint. -/
namespace CoastlineQ.Own.RealAuthor
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open scoped Classical
noncomputable section

variable {j t : ℕ} (A : TM j) (pad : ℕ)
abbrev original := (Finish.checkpoint A pad).input
def simulated (y : Cfg j A.Q) := packetReplayCfg A (original A pad) (A.retargetCfg y)
def state (y : Cfg j A.Q) : (machine A).toTM.Q :=
  (MotionLift.replay A).f (expected (packetReplayTM A).toNTM (simulated A pad y))
abbrev whenAt (t : ℕ) := stamp j (Shore.page A pad).length (Shore.total A pad).length t

def Event (z : Cfg 1 (machine A).toTM.Q) :=
  Author.emits A z.state ∧ (z.work 0).head=verdictAddr j ∧
  z.input.head=Park.origin A ∧ z.output.head=1 ∧ (z.work 0).read=Γ.zero ∧
  ((machine A).toTM.δ z.state z.input.read (fun _ => (z.work 0).read) z.output.read).2.1 0=Γw.one ∧
  ∃ z', (machine A).toTM.step z=some z' ∧ (z'.work 0).cells (verdictAddr j)=Γ.one

private theorem paid {M : TM 1} {z : Cfg 1 M.Q} {p : ℕ}
    (live : z.state≠M.qhalt) (pos : 0<p) (head : (z.work 0).head=p)
    (write : (M.δ z.state z.input.read (fun _ => (z.work 0).read) z.output.read).2.1 0=Γw.one) :
    ∃ z', M.step z=some z' ∧ (z'.work 0).cells p=Γ.one := by
  obtain ⟨u,m⟩ : ∃ u, M.step z=some u := by
    rw [TM.step,ite_eq_right live]
    exact ⟨_,rfl⟩
  refine ⟨u,m,?_⟩
  have cell := (Coast.Native.exactLocalStep m rfl).2.2 (.work p)
  rw [show (u.work 0).cells p=_ from cell]
  change (if (z.work 0).head≠0 ∧ p=(z.work 0).head then
    (M.δ z.state z.input.read (fun _ => (z.work 0).read) z.output.read).2.1 0 |>.toΓ
    else (z.work 0).cells p)=Γ.one
  rw [ite_eq_left (show (z.work 0).head≠0 ∧ p=(z.work 0).head by omega),write]
  rfl

private theorem join {m : ℕ} {y : Cfg 1 (packedPacketReplayTM A).Q}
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

private theorem material {u : Cfg j A.Q} (last : Last A u)
    (clean : Author.clean A) (origin : u.input.StartInvariant)
    (y : Cfg 1 (packedPacketReplayTM A).Q)
    (here : y.state=expected (packetReplayTM A).toNTM (simulated A pad u))
    (inp : y.input=(simulated A pad u).input)
    (out : y.output=transitionTape (simulated A pad u).output)
    (head : (y.work 0).head=verdictAddr j) (zero : (y.work 0).read=Γ.zero) :
    Event A ((MotionLift.replay A).embed y) := by
  let N := (packetReplayTM A).toNTM
  let c := simulated A pad u
  let L := MotionLift.replay A
  have mark : (writes N c (Fin.last j)).1=Γw.one :=
    (NoEmit.last_command A (original A pad) u).trans last.command
  have stop : (action N c).1=N.qhalt :=
    Author.record_clean A clean c.state c.input.read (fun i => (c.work i).read)
      c.output.read last.live mark
  have writer : Author.emits A (L.f y.state) := by
    obtain ⟨f,g,d,i,o,rc,lm,mat,eq,one⟩ := source N c stop mark
    exact ⟨f,g,d,i,o,rc,lm,mat,congrArg L.f (here.trans eq),one⟩
  have bit : ((machine A).toTM.δ (L.f y.state) y.input.read
      (fun _ => (y.work 0).read) y.output.read).2.1 0=Γw.one := by
    have go : y.state≠(packedPacketReplayTM A).qhalt :=
      fun e => active N c (here.symm.trans e)
    rw [L.row _ _ _ _ go,here,zero]
    exact writes_one N c mark _ _
  have inHead : y.input.head=Park.origin A := by rw [inp];rfl
  have outHead : y.output.head=1 := by
    rw [out]
    change (transitionTape u.input).head=1
    rw [Visit.park_head _ origin,last.origin]
    decide
  exact ⟨writer,head,inHead,outHead,zero,bit,paid (M:=(machine A).toTM) (z:=L.embed y)
    (MotionLift.replay_live A y.state) (by unfold verdictAddr;omega) head bit⟩

variable {f : Cfg j A.Q}

/-- The supplied predecessor determines every simulator register,
including both carry arrays and the false materialization bit. -/
theorem exact_state (norm : Reset.marked A) (clean : Author.clean A) (pos : 0<t)
    (r : A.reachesIn t (A.initCfg (Shore.page A pad)) f) (halt : A.halted f)
    (yes : f.output.cells 1=Γ.one) :
    ∃ u, A.reachesIn (t-1) (A.initCfg (Shore.page A pad)) u ∧ A.step u=some f ∧ Last A u ∧
      ∃ z, (machine A).toTM.reachesIn (whenAt A pad t) (Finish.checkpoint A pad) z ∧
        z.state=state A pad u ∧ Event A z := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨u,pre,step,prior⟩ := last A norm clean r halt yes
  have enough := positive A pre prior
  let i := original A pad
  have hi : i.StartInvariant := Tape.StartInvariant.init_ofBool
    (encodeDesc (machine A) ++ Shore.suffix pad)
  have free : i.read≠Γ.start := hi.read_ne_start (Nat.succ_pos _)
  obtain ⟨v,before,corr⟩ := boundary A i _ hi free pre
  let c := simulated A pad u
  have live : c.state≠(packetReplayTM A).toNTM.qhalt := prior.live
  have work : c.work (Fin.last j)=u.output := A.retargetCfg_work_last u
  have orig := (reachesIn_startInvariant pre (Tape.StartInvariant.init_ofBool _)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil).1
  obtain ⟨y,after,here,inp,out,head,zero⟩ := seek (packetReplayTM A).toNTM c corr live enough
    (by rw [work];exact prior.parked) (by rw [work];exact prior.old) free orig
  have full := (packedPacketReplayTM A).reachesIn_trans before after
  exact ⟨u,pre,step,prior,_,join A pad free full,congrArg (MotionLift.replay A).f here,
    material A pad prior clean orig y here inp out head zero⟩

theorem author (norm : Reset.marked A) (clean : Author.clean A) (pos : 0<t)
    (r : A.reachesIn t (A.initCfg (Shore.page A pad)) f) (halt : A.halted f)
    (_one : f.input.head=1) (yes : f.output.cells 1=Γ.one) :
    ∃ z, (machine A).toTM.reachesIn
        (stamp j (Shore.page A pad).length (Shore.total A pad).length t)
        (rawCompilerCheckpoint A (Shore.suffix pad)) z ∧
      Author.emits A z.state ∧ (z.work 0).head=verdictAddr j ∧
      z.input.head=Park.origin A ∧ z.output.head=1 ∧ (z.work 0).read=Γ.zero ∧
      ((machine A).toTM.δ z.state z.input.read (fun _ => (z.work 0).read) z.output.read).2.1 0=Γw.one ∧
      ∃ z', (machine A).toTM.step z=some z' ∧ (z'.work 0).cells (verdictAddr j)=Γ.one := by
  obtain ⟨_,_,_,_,z,path,_,event⟩ := exact_state A pad norm clean pos r halt yes
  exact ⟨z,path,event⟩

end
end CoastlineQ.Own.RealAuthor
#print axioms CoastlineQ.Own.RealAuthor.exact_state
#print axioms CoastlineQ.Own.RealAuthor.author
