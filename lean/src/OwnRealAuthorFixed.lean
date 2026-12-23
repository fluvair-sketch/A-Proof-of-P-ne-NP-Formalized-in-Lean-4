import OwnRealAuthorFixedData

/-! One fixed write state for every positive padding of the reset
publisher. The terminal vote sets all earlier writable commands to
blank/right and the last to ONE/stay. No carry survives into this
particular high-slot control. -/
namespace CoastlineQ.Own.RealAuthor
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (viewMeta)
noncomputable section

variable {j t : ℕ}

private theorem firstZero (d : List Bool) (n : ℕ) (pos : 0<n) (p : Tape)
    (same : p = {Tape.init ((d ++ List.replicate n false).map Γ.ofBool) with head:=d.length+1}) :
    p.read = Γ.zero := by
  rw [same]
  change (Tape.init ((d ++ List.replicate n false).map Γ.ofBool)).cells (d.length+1) = Γ.zero
  rw [Tape.init_cells_succ,List.getElem?_map,List.getElem?_append_right le_rfl,Nat.sub_self]
  simp [pos,Γ.ofBool]

theorem original_zero (A : TM j) (pad : ℕ) (large : 0<pad) :
    (original A pad).read=Γ.zero :=
  firstZero (encodeDesc (machine A)) pad large (original A pad) rfl

def standard (A : TM j) (u : Cfg j A.Q) :=
  A.δ u.state Γ.start (fun k => (u.work k).read) u.output.read =
    (A.qhalt,fun _ => Γw.blank,Γw.one,Dir3.right,fun _ => Dir3.right,Dir3.stay)

theorem final_vote (B : TM j) {u : Cfg (j+2) (sourceMachine B).Q}
    (old : Last (sourceMachine B) u) : standard (sourceMachine B) u := by
  have no : u.output.read≠Γ.start := by
    intro e
    have bit := old.command
    unfold Publish.command at bit
    rw [e] at bit
    exact Publish.off_marker (Reset.normalize B) _ _ _ bit
  rw [standard,vote B u old]
  simp only [sourceMachine,Publish.machine,idleDir,ite_eq_right no]
  rw [ite_eq_left (show True ∧ u.output.read≠Γ.start from ⟨trivial,no⟩)]
  rfl

private theorem actions (A : TM j) (pad : ℕ) (large : 0<pad) {u : Cfg j A.Q}
    (mark : u.input.read=Γ.start) (ready : standard A u) :
    let N := (packetReplayTM A).toNTM
    let c := simulated A pad u
    (action N c).1=N.qhalt ∧ writes N c=finalActions j ∧ saved N c=(Γw.blank,Dir3.right) ∧
      (action N c).2.2.2.1=Dir3.stay ∧ c.input.read=Γ.zero ∧ c.output.read=Γ.start := by
  have bank : (fun b : Fin j => ((A.retargetCfg u).work b.castSucc).read) =
      (fun b => (u.work b).read) := by
    funext b
    rw [A.retargetCfg_work_lt u _ b.isLt]
    rfl
  have first := original_zero A pad large
  unfold standard at ready
  dsimp only
  unfold writes
  simp only [action,saved,simulated,TM.toNTM,packetReplayTM,packetReplayCfg,
    TM.retargetOutput,TM.retargetCfg_state,TM.retargetCfg_input,TM.retargetCfg_work_last,
    bank,mark,first,ready]
  refine ⟨trivial,?_,rfl,rfl,trivial,trivial⟩
  funext i
  by_cases h : i.val<j <;> simp [finalActions,h]

private theorem clear (A : TM j) (pad : ℕ) {u : Cfg j A.Q}
    (far : ∀ k, 2≤(u.work k).head) (d : Dir3) (move : d≠.stay) :
    flags (simulated A pad u) (finalActions j) d = fun _ => false := by
  funext i
  apply decide_eq_false
  rintro ⟨one,dir⟩
  by_cases h : i.val<j
  · change ((A.retargetCfg u).work i).head=1 at one
    rw [A.retargetCfg_work_lt u _ h] at one
    have atLeast := far ⟨i.val,h⟩
    omega
  rw [finalActions,ite_eq_right h] at dir
  exact move dir.symm

variable (B : TM j) (pad : ℕ)

theorem fixed_state (large : 0<pad) {x : List Bool} {u : Cfg (j+2) (sourceMachine B).Q}
    (path : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg x) u)
    (h : Last (sourceMachine B) u) : state (sourceMachine B) pad u=fixed B := by
  obtain ⟨stop,write,out,move,input,marker⟩ := actions (sourceMachine B) pad large h.marker (final_vote B h)
  have far := vote_heads B path h
  unfold state expected
  rw [stop,write,out,move,input,marker]
  erw [clear _ pad far .right (by decide),clear _ pad far .left (by decide)]
  rfl

variable {f : Cfg (j+2) (sourceMachine B).Q}

theorem fixed_author (large : 0<pad) (pos : 0<t)
    (r : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg (Shore.page (sourceMachine B) pad)) f)
    (halt : (sourceMachine B).halted f) (yes : f.output.cells 1=Γ.one) :
    ∃ z, (machine (sourceMachine B)).toTM.reachesIn
      (stamp (j+2) (Shore.page (sourceMachine B) pad).length (Shore.total (sourceMachine B) pad).length t)
      (rawCompilerCheckpoint (sourceMachine B) (Shore.suffix pad)) z ∧
      z.state=fixed B ∧ Event (sourceMachine B) z := by
  obtain ⟨u,pre,_,old,z,path,eq,event⟩ := exact_state (sourceMachine B) pad
    (Publish.marked _) (Publish.clean _) pos r halt yes
  exact ⟨z,path,eq.trans (fixed_state B pad large pre old),event⟩

theorem fixed_read (large : 0<pad) (pos : 0<t)
    (r : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg (Shore.page (sourceMachine B) pad)) f)
    (halt : (sourceMachine B).halted f) (yes : f.output.cells 1=Γ.one) :
    ∃ z, (machine (sourceMachine B)).toTM.reachesIn
      (whenAt (sourceMachine B) pad t) (Finish.checkpoint (sourceMachine B) pad) z ∧
      viewMeta z=fixed_meta B ∧ Event (sourceMachine B) z := by
  obtain ⟨z,path,eq,event⟩ := fixed_author B pad large pos r halt yes
  refine ⟨z,path,?_,event⟩
  rw [viewMeta,eq,event.2.1,event.2.2.1,event.2.2.2.1]
  rfl

end
end CoastlineQ.Own.RealAuthor
#print axioms CoastlineQ.Own.RealAuthor.fixed_state
#print axioms CoastlineQ.Own.RealAuthor.fixed_author
#print axioms CoastlineQ.Own.RealAuthor.fixed_read
