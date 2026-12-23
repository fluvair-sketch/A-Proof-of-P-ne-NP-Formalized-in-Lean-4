import OwnAuthorTable
import OwnNoEmitReplay
import OwnFinish

/-! Before the last accepting source step the verdict cell is not ONE.
The final write must be a genuine command at cell 1. The source input
marker at that step follows from normalization, not from head motion
alone. The clock starts at the raw compiler checkpoint. -/
namespace CoastlineQ.Own.RealAuthor
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (metaAtMost viewMeta)
open Macro (Physical)
open scoped Classical
noncomputable section

def cut (k m : ℕ) := 1+3*k*m+1+blockStart k (m+1)
def stamp (j n b t : ℕ) :=
  b+n+7+macroPos (j+1) (t-1)+(1+3*(j+1)*(t-1)+1+blockStart (j+1) t)+(verdictAddr j-1)

theorem formula (j n b s : ℕ) :
    stamp j n b (s+1) = b+n+7+(6*(j+1)*s^2+6*s)+(6*(j+1)*s+3)+(3*j+1) := by
  rw [stamp,Nat.add_sub_cancel,Finish.macro_formula,blockStart,blockWidth,Nat.add_sub_cancel,
    verdictAddr,show 3*j+2-1=3*j+1 by omega]
  ring

variable {j t : ℕ} (A : TM j)

structure Last (y : Cfg j A.Q) : Prop where
  live : y.state≠A.qhalt
  marker : y.input.read=Γ.start
  origin : y.input.head=0
  parked : y.output.head=1
  old : y.output.cells 1≠Γ.one
  command : Publish.command A y=Γw.one

theorem last (norm : Reset.marked A) (clean : Author.clean A)
    {x : List Bool} {f : Cfg j A.Q} (r : A.reachesIn (t+1) (A.initCfg x) f)
    (halt : A.halted f) (yes : f.output.cells 1=Γ.one) :
    ∃ y, A.reachesIn t (A.initCfg x) y ∧ A.step y=some f ∧ Last A y := by
  obtain ⟨y,pre,endAt⟩ := TM.reachesIn_split_internal (a:=t) (b:=1) r
  obtain ⟨d,move,tail⟩ := TM.reachesIn_succ_iff.mp endAt
  obtain rfl := TM.reachesIn_zero_iff.mp tail
  have go := A.state_ne_qhalt_of_step move
  have input := (reachesIn_startInvariant pre (Tape.StartInvariant.init_ofBool _)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil).1
  have old := Publish.Clean.prefix (show Publish.Clean A from clean) pre go
  refine ⟨y,pre,move,?_⟩
  rw [TM.step,ite_eq_right go] at move
  rw [←Option.some.inj move] at halt yes
  have mark := norm.2 y.state y.input.read (fun i => (y.work i).read) y.output.read go halt
  have home : y.input.head=0 := by
    by_contra ne
    exact input.read_ne_start (by omega) mark
  let action := A.δ y.state y.input.read (fun i => (y.work i).read) y.output.read
  change (y.output.writeAndMove (Publish.command A y).toΓ action.2.2.2.2.2).cells 1=Γ.one at yes
  rw [Tape.writeAndMove,Tape.move_cells,Tape.write] at yes
  split at yes
  · exact (old yes).elim
  simp only [Function.update_apply] at yes
  split at yes
  · rename_i eq
    refine ⟨go,mark,home,eq.symm,old,?_⟩
    cases e : Publish.command A y <;> rw [e] at yes <;> first | rfl | contradiction
  · exact (old yes).elim

theorem positive {x : List Bool} {y : Cfg j A.Q}
    (pre : A.reachesIn t (A.initCfg x) y) (last : Last A y) : 1≤t := by
  cases t with
  | zero =>
    have h := TM.reachesIn_zero_iff.mp pre
    have bad := last.parked
    rw [←h] at bad
    exact (Nat.zero_ne_one bad).elim
  | succ => exact Nat.succ_pos _

private theorem initial (i : Tape) (x : List Bool) (hi : i.StartInvariant) :
    Corr (packetReplayTM A).toNTM 0 (packedPacketStart A i x)
      (packetReplayCfg A i (A.retargetCfg (A.initCfg x))) := by
  have empty : (packetReplayCfg A i (A.retargetCfg (A.initCfg x))).work =
      (fun _ => Tape.init []) := by
    funext a
    change (if _ : a.val<j then Tape.init [] else Tape.init [])=Tape.init []
    split <;> rfl
  refine ⟨rfl,Nat.zero_le _,rfl,rfl,?_,?_,hi.2,(Tape.StartInvariant.init_ofBool x).2⟩
  · rw [empty]
    exact simInvAt_init (j+1)
  rw [empty]
  intro _ n pos
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  exact Tape.init_nil_cells_succ m

theorem boundary (i : Tape) (x : List Bool) (hi : i.StartInvariant) (free : i.read≠Γ.start)
    {y : Cfg j A.Q} (pre : A.reachesIn t (A.initCfg x) y) :
    ∃ z, (packedPacketReplayTM A).reachesIn (macroPos (j+1) t) (packedPacketStart A i x) z ∧
      Corr (packetReplayTM A).toNTM t z (packetReplayCfg A i (A.retargetCfg y)) := by
  let N := (packetReplayTM A).toNTM
  have via := (packet_replay_from_source A i free (Tape.StartInvariant.init_ofBool x) pre).1
  have room : metaAtMost i.head (viewMeta (packedPacketStart A i x)) :=
    ⟨le_rfl,Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨z,path,corr,_,_⟩ := MacroPath.transport N (Nat.succ_pos _) (Macro.price N (Nat.succ_pos _))
    (initial A i x hi) via room
  have time : MacroPath.duration (j+1) 0 t = macroPos (j+1) t := by
    simpa only [macroPos,Nat.zero_add] using MacroPath.positions (j+1) 0 t
  rw [time] at path
  rw [Nat.zero_add] at corr
  exact ⟨z,path,corr⟩

end
end CoastlineQ.Own.RealAuthor
#print axioms CoastlineQ.Own.RealAuthor.formula
#print axioms CoastlineQ.Own.RealAuthor.last
#print axioms CoastlineQ.Own.RealAuthor.boundary
