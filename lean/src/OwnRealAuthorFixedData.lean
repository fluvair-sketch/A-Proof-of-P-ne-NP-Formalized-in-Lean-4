import OwnRealAuthor
import OwnPublish

/-! For a reset source, the move into its halt never takes a writable
head left. The next step into the publisher's vote moves every head
right. Thus all publisher work heads are above 1 at the vote. -/
namespace CoastlineQ.Own.RealAuthor
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open Publish (Phase)
open KnotRoundTrip.Next.Coast.Native (Meta)
noncomputable section

variable {j t : ℕ} (B : TM j)

abbrev sourceMachine := Publish.machine (Reset.normalize B)

def finalActions (n : ℕ) : Actions (n+1) :=
  fun i => if i.val<n then (Γw.blank,Dir3.right) else (Γw.one,Dir3.stay)

def fixed : (machine (sourceMachine B)).toTM.Q :=
  (MotionLift.replay (sourceMachine B)).f (SimQ.scatter1
    ((packetReplayTM (sourceMachine B)).toNTM.qhalt,finalActions (j+2),(.blank,.right),
      .stay,.zero,.start,Author.highSlot (j+2),fun _ => false,fun _ => false,true,false))

def fixed_meta : Meta (machine (sourceMachine B)).toTM.Q :=
  ⟨fixed B,Park.origin (sourceMachine B),verdictAddr (j+2),1⟩

theorem fixed_emits : Author.emits (sourceMachine B) (fixed B) := by
  refine ⟨finalActions (j+2),(.blank,.right),.stay,.zero,.start,
    fun _ => false,fun _ => false,false,rfl,?_⟩
  simp [finalActions]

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

private theorem inbound (q : (sourceMachine B).Q) (i : Γ) (w : Fin (j+2) → Γ) (o : Γ)
    (vote : ((sourceMachine B).δ q i w o).1 = Phase.vote true) :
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

theorem vote (z : Cfg (j+2) (sourceMachine B).Q) (h : Last (sourceMachine B) z) :
    z.state = Phase.vote true := by
  have bit := h.command
  unfold Publish.command at bit
  cases e : z.state with
  | run q b =>
    simp only [e,sourceMachine,Publish.machine] at bit
    split at bit <;> contradiction
  | vote b =>
    simp only [e,sourceMachine,Publish.machine] at bit
    split at bit
    · cases b
      · contradiction
      · rfl
    contradiction
  | _ => rw [e] at bit;contradiction

theorem vote_heads {x : List Bool} {z : Cfg (j+2) (sourceMachine B).Q}
    (path : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg x) z)
    (h : Last (sourceMachine B) z) : ∀ k, 2≤(z.work k).head := by
  have phase := vote B z h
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
    obtain ⟨prior,dir⟩ := inbound B u.state u.input.read (fun k => (u.work k).read) u.output.read phase
    intro k
    have pos := endHeads B pre prior k
    dsimp only
    rw [dir,Tape.writeAndMove,Tape.move,Tape.write_head]
    exact Nat.succ_le_succ pos

end
end CoastlineQ.Own.RealAuthor
#print axioms CoastlineQ.Own.RealAuthor.fixed_emits
#print axioms CoastlineQ.Own.RealAuthor.vote
#print axioms CoastlineQ.Own.RealAuthor.vote_heads
