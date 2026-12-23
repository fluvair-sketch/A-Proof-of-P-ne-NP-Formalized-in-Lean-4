import OwnRealZeroData

/-! The positive proof's control argument is independent of the ballot
value. Re-establish the local movement lemmas for either vote and use
the ZERO transition, keeping the accepted-run theorem unchanged. -/
namespace CoastlineQ.Own.RealZero
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open Publish (Phase)
open RealAuthor (sourceMachine action writes saved flags simulated expected state)
noncomputable section

variable {j t : ℕ} (B : TM j)

private def nearEnd {Q : Type} (stop : Q) : Phase Q → Prop
  | .run q _ => q=stop
  | .vote _ => True
  | _ => False

private theorem reset_final (q : (Reset.normalize B).Q) (i : Γ) (w : Fin j → Γ) (o : Γ)
    (go : q≠(Reset.normalize B).qhalt)
    (halt : ((Reset.normalize B).δ q i w o).1=(Reset.normalize B).qhalt) :
    (∀ k, ((Reset.normalize B).δ q i w o).2.2.2.2.1 k≠Dir3.left) ∧
      ((Reset.normalize B).δ q i w o).2.2.2.2.2≠Dir3.left := by
  cases q with
  | inl q =>
    simp only [Reset.normalize,seqTM] at halt
    split at halt
    · exact (Bool.false_ne_true (Sum.inr.inj halt)).elim
    exact (Sum.inl_ne_inr halt).elim
  | inr q =>
    have idle (s : Γ) : idleDir s≠Dir3.left := by cases s <;> decide
    cases q with
    | false => exact ⟨fun k => idle (w k),idle o⟩
    | true => exact (go rfl).elim

private theorem safeMove (q : (sourceMachine B).Q) (i : Γ) (w : Fin (j+2) → Γ) (o : Γ)
    (near : nearEnd (Reset.normalize B).qhalt ((sourceMachine B).δ q i w o).1) :
    ∀ k, ((sourceMachine B).δ q i w o).2.2.2.2.1 k≠Dir3.left := by
  cases q with
  | boot => exact False.elim near
  | prepare => exact ((Reset.clean B).1 near).elim
  | run q b =>
    by_cases stop : q=(Reset.normalize B).qhalt
    · simp [sourceMachine,Publish.machine,stop]
    simp only [sourceMachine,Publish.machine,ite_eq_right stop,nearEnd] at near ⊢
    obtain ⟨work,out⟩ := reset_final B q i (fun a => w (Publish.bank a))
      (w (Publish.data j)) stop near
    apply Publish.lanes
    · intro a
      rw [Publish.on_bank]
      exact work a
    · rw [Publish.on_data]
      exact out
    · rw [Publish.on_shadow,Publish.adjust]
      split
      · decide
      exact out
  | vote b =>
    simp only [sourceMachine,Publish.machine]
    split <;> exact fun _ => (by decide : Dir3.right≠Dir3.left)
  | halt => exact False.elim near

private theorem inbound (b₀ : Bool) (q : (sourceMachine B).Q) (i : Γ) (w : Fin (j+2) → Γ) (o : Γ)
    (vote : ((sourceMachine B).δ q i w o).1 = Phase.vote b₀) :
    nearEnd (Reset.normalize B).qhalt q ∧ ∀ k, ((sourceMachine B).δ q i w o).2.2.2.2.1 k=.right := by
  cases q with
  | run q b =>
    simp only [sourceMachine,Publish.machine] at vote ⊢
    split at vote
    · rename_i eq
      rw [ite_eq_left eq]
      exact ⟨eq,fun _ => rfl⟩
    contradiction
  | vote b =>
    refine ⟨trivial,?_⟩
    simp only [sourceMachine,Publish.machine]
    split <;> exact fun _ => rfl
  | _ => contradiction

private theorem endHeads {x : List Bool} {z : Cfg (j+2) (sourceMachine B).Q}
    (path : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg x) z)
    (near : nearEnd (Reset.normalize B).qhalt z.state) : ∀ k, 1≤(z.work k).head := by
  cases t with
  | zero =>
    rw [←TM.reachesIn_zero_iff.mp path] at near
    exact False.elim near
  | succ t =>
    obtain ⟨u,pre,endAt⟩ := TM.reachesIn_split_internal (a:=t) (b:=1) path
    obtain ⟨v,move,rest⟩ := TM.reachesIn_succ_iff.mp endAt
    obtain rfl := TM.reachesIn_zero_iff.mp rest
    have good := (reachesIn_startInvariant pre (Tape.StartInvariant.init_ofBool _)
      (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil).2.1
    have live := (sourceMachine B).state_ne_qhalt_of_step move
    rw [TM.step,ite_eq_right live] at move
    rw [←Option.some.inj move] at near ⊢
    let w := fun k => (u.work k).read
    let a := (sourceMachine B).δ u.state u.input.read w u.output.read
    intro k
    have dir : a.2.2.2.2.1 k ≠ .left := safeMove B _ _ _ _ near k
    change 1 ≤ ((u.work k).writeAndMove (a.2.1 k).toΓ (a.2.2.2.2.1 k)).head
    by_cases zero : (u.work k).head=0
    · have r : a.2.2.2.2.1 k = .right :=
        ((sourceMachine B).δ_right_of_start u.state u.input.read w u.output.read).2.1 k
          (by unfold w;rw [Tape.read,zero];exact (good k).1)
      rw [r,Tape.writeAndMove,Tape.move,Tape.write_head]
      exact Nat.succ_pos _
    cases h : a.2.2.2.2.1 k with
    | left => exact (dir h).elim
    | right => rw [Tape.writeAndMove,Tape.move,Tape.write_head];exact Nat.succ_pos _
    | stay => rw [Tape.writeAndMove,Tape.move,Tape.write_head];omega

theorem vote_heads {x : List Bool} {z : Cfg (j+2) (sourceMachine B).Q}
    (path : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg x) z)
    {b : Bool} (phase : z.state=Phase.vote b) : ∀ k, 2≤(z.work k).head := by
  cases t with
  | zero =>
    rw [←TM.reachesIn_zero_iff.mp path] at phase
    contradiction
  | succ t =>
    obtain ⟨u,pre,endAt⟩ := TM.reachesIn_split_internal (a:=t) (b:=1) path
    obtain ⟨v,move,rest⟩ := TM.reachesIn_succ_iff.mp endAt
    obtain rfl := TM.reachesIn_zero_iff.mp rest
    have live := (sourceMachine B).state_ne_qhalt_of_step move
    rw [TM.step,ite_eq_right live] at move
    rw [←Option.some.inj move] at phase ⊢
    obtain ⟨prior,dir⟩ := inbound B b u.state u.input.read (fun k => (u.work k).read) u.output.read phase
    intro k
    have pos := endHeads B pre prior k
    dsimp only
    rw [dir,Tape.writeAndMove,Tape.move,Tape.write_head]
    exact Nat.succ_le_succ pos

def standard (A : TM j) (u : Cfg j A.Q) :=
  A.δ u.state Γ.start (fun k => (u.work k).read) u.output.read =
    (A.qhalt,fun _ => Γw.blank,Γw.zero,Dir3.right,fun _ => Dir3.right,Dir3.stay)

theorem ballot {u : Cfg (j+2) (sourceMachine B).Q}
    (old : Last B u) : standard (sourceMachine B) u := by
  rw [standard,old.vote]
  simp only [sourceMachine,Publish.machine,idleDir,ite_eq_right old.off]
  rw [ite_eq_left (show True ∧ u.output.read≠Γ.start from ⟨trivial,old.off⟩)]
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
  have first := RealAuthor.original_zero A pad large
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

theorem fixed_state (pad : ℕ) (large : 0<pad) {x : List Bool} {u : Cfg (j+2) (sourceMachine B).Q}
    (path : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg x) u)
    (h : Last B u) : state (sourceMachine B) pad u=fixed B := by
  obtain ⟨stop,write,out,move,input,marker⟩ := actions (sourceMachine B) pad large h.marker (ballot B h)
  have far := vote_heads B path h.vote
  unfold state expected
  rw [stop,write,out,move,input,marker]
  erw [clear _ pad far .right (by decide),clear _ pad far .left (by decide)]
  rfl

end
end CoastlineQ.Own.RealZero
#print axioms CoastlineQ.Own.RealZero.vote_heads
#print axioms CoastlineQ.Own.RealZero.fixed_state
