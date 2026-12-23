import OwnRealAuthorFixed

/-! The rejected vote has its own simulator control. It cannot be
an emitting control, irrespective of any actual path or input. -/
namespace CoastlineQ.Own.RealZero
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open Publish (Phase)
open RealAuthor (sourceMachine Actions)
open KnotRoundTrip.Next.Coast.Native (Meta)
noncomputable section

variable {j t : ℕ} (B : TM j)

def finalActions (n : ℕ) : Actions (n+1) :=
  fun i => if i.val<n then (Γw.blank,Dir3.right) else (Γw.zero,Dir3.stay)

def fixed : (machine (sourceMachine B)).toTM.Q :=
  (MotionLift.replay (sourceMachine B)).f (SimQ.scatter1
    ((packetReplayTM (sourceMachine B)).toNTM.qhalt,finalActions (j+2),(.blank,.right),
      .stay,.zero,.start,Author.highSlot (j+2),fun _ => false,fun _ => false,true,false))

def fixed_meta : Meta (machine (sourceMachine B)).toTM.Q :=
  ⟨fixed B,Park.origin (sourceMachine B),verdictAddr (j+2),1⟩

theorem silent : ¬Author.emits (sourceMachine B) (fixed B) := by
  rintro ⟨f,g,d,a,b,rc,lm,mat,eq,one⟩
  have hit := (MotionLift.replay (sourceMachine B)).inj eq
  have pair := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hit)))
  have action : finalActions (j+2)=f := congrArg (fun x => x.2.1) pair
  rw [←action] at one
  simp [finalActions] at one

theorem ne : fixed B ≠ RealAuthor.fixed B := by
  intro eq
  have marked := RealAuthor.fixed_emits B
  rw [←eq] at marked
  exact silent B marked

structure Last (u : Cfg (j+2) (sourceMachine B).Q) : Prop where
  live : u.state≠(sourceMachine B).qhalt
  vote : u.state=Phase.vote false
  marker : u.input.read=Γ.start
  parked : u.output.head=1
  off : u.output.read≠Γ.start
  old : u.output.cells 1≠Γ.one

private theorem terminal (q : (sourceMachine B).Q) (i : Γ) (w : Fin (j+2) → Γ) (o : Γ)
    (live : q≠(sourceMachine B).qhalt)
    (stop : ((sourceMachine B).δ q i w o).1=(sourceMachine B).qhalt) :
    ∃ b, q=Phase.vote b ∧ i=Γ.start ∧ o≠Γ.start ∧
      ((sourceMachine B).δ q i w o).2.2.1=Γw.ofBool b := by
  cases q with
  | run q b =>
    simp only [sourceMachine,Publish.machine] at stop
    split at stop <;> contradiction
  | vote b =>
    simp only [sourceMachine,Publish.machine] at stop ⊢
    split at stop
    · rename_i h
      exact ⟨b,rfl,h.1,h.2,by rw [ite_eq_left h]⟩
    contradiction
  | halt => exact (live rfl).elim
  | _ => contradiction

theorem last {x : List Bool} {f : Cfg (j+2) (sourceMachine B).Q}
    (r : (sourceMachine B).reachesIn (t+1) ((sourceMachine B).initCfg x) f)
    (halt : (sourceMachine B).halted f) (no : f.output.cells 1=Γ.zero) :
    ∃ u, (sourceMachine B).reachesIn t ((sourceMachine B).initCfg x) u ∧
      (sourceMachine B).step u=some f ∧ Last B u := by
  obtain ⟨u,pre,endAt⟩ := TM.reachesIn_split_internal (a:=t) (b:=1) r
  obtain ⟨v,move,tail⟩ := TM.reachesIn_succ_iff.mp endAt
  obtain rfl := TM.reachesIn_zero_iff.mp tail
  have live := (sourceMachine B).state_ne_qhalt_of_step move
  have old := (Publish.clean (Reset.normalize B)).prefix pre live
  have start := (reachesIn_startInvariant pre (Tape.StartInvariant.init_ofBool _)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil).2.2
  have short := ((Publish.safe (Reset.normalize B)).head pre).1
  refine ⟨u,pre,move,?_⟩
  rw [TM.step,ite_eq_right live] at move
  rw [←Option.some.inj move] at halt no
  obtain ⟨b,phase,mark,off,write⟩ := terminal B u.state u.input.read
    (fun k => (u.work k).read) u.output.read live halt
  have positive : u.output.head≠0 := fun h => off (by rw [Tape.read,h];exact start.1)
  have parked : u.output.head=1 := by omega
  dsimp only at no
  rw [write,Tape.writeAndMove,Tape.move_cells,Tape.write,ite_eq_right positive] at no
  simp only [parked,Function.update_self,Γw.ofBool_toΓ] at no
  have b0 : b=false := by cases b <;> first | rfl | contradiction
  exact ⟨live,by rw [phase,b0],mark,parked,off,old⟩

theorem positive {x : List Bool} {u : Cfg (j+2) (sourceMachine B).Q}
    (pre : (sourceMachine B).reachesIn t ((sourceMachine B).initCfg x) u)
    (h : Last B u) : 1≤t := by
  cases t with
  | zero =>
    have p := h.parked
    rw [←TM.reachesIn_zero_iff.mp pre] at p
    exact (Nat.zero_ne_one p).elim
  | succ => exact Nat.succ_pos _

end
end CoastlineQ.Own.RealZero
#print axioms CoastlineQ.Own.RealZero.ne
#print axioms CoastlineQ.Own.RealZero.last
