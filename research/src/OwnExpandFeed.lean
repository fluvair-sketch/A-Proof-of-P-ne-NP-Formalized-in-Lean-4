import OwnExpandPrepare
import Complexitylib.Models.TuringMachine.Subroutines.MoveLeftStep

/-! Drive an arbitrary short machine directly from the freshly
printed work tape. A single reset takes its heads from cell one to
the original markers. Thereafter each source step takes one step. -/
namespace CoastlineQ.Own.Expand
open Complexity Complexity.TM
open Pace (raw ready parked)
open scoped Classical
noncomputable section

variable {j : ℕ}
def writes (w : Fin (3+j) → Γ) (a : Fin j → Γw) (p : Fin (3+j)) :=
  if h : p.val<3 then readBackWrite (w p) else a (extraIdx p (Nat.le_of_not_gt h))
def moves (i : Dir3) (d : Fin j → Dir3) (p : Fin (3+j)) :=
  if p=drive j then i else
  if h : p.val<3 then Dir3.right else d (extraIdx p (Nat.le_of_not_gt h))

theorem apart (r : Fin j) : bank r≠drive j := by
  intro e
  have a := congrArg Fin.val e
  change 3+r.val=2 at a
  omega

def feed (A : TM j) : TM (3+j) where
  Q := Option A.Q
  qstart := none
  qhalt := some A.qhalt
  δ s i w o := match s with
    | none =>
      (some A.qstart,fun p => readBackWrite (w p),readBackWrite o,
        idleDir i,fun p => moveLeftDir (w p),moveLeftDir o)
    | some q =>
      let a := A.δ q (w (drive j)) (fun r => w (bank r)) o
      (some a.1,writes w a.2.1,a.2.2.1,idleDir i,
        moves a.2.2.2.1 a.2.2.2.2.1,a.2.2.2.2.2)
  δ_right_of_start := by
    intro s i w o
    cases s with
    | none => exact ⟨idleDir_right_of_start,fun _ => moveLeftDir_right_of_start,moveLeftDir_right_of_start⟩
    | some q =>
      obtain ⟨a,b,z⟩ := A.δ_right_of_start q (w (drive j)) (fun r => w (bank r)) o
      refine ⟨idleDir_right_of_start,fun p h => ?_,z⟩
      dsimp only [moves]
      split
      · next eq => exact a (eq ▸ h)
      split
      · rfl
      next u =>
        apply b
        have eq : bank (extraIdx p (Nat.le_of_not_gt u))=p := by
          apply Fin.ext
          change 3+(p.val-3)=p.val
          omega
        rwa [eq]

def nextWork (w : Work j) (a : Fin j → Γw) (i : Dir3) (d : Fin j → Dir3) : Work j :=
  fun p => (w p).writeAndMove (writes (fun t => (w t).read) a p).toΓ (moves i d p)

theorem bank_read (w : Work j) (a : Fin j → Γw) (i : Dir3) (d : Fin j → Dir3) (r : Fin j) :
    nextWork w a i d (bank r)=(w (bank r)).writeAndMove (a r).toΓ (d r) := by
  simp only [nextWork,writes,moves,ite_eq_right (apart r),dite_eq_right (bank_ge j r),bank_extra]

theorem drive_read (w : Work j) (a : Fin j → Γw) (i : Dir3) (d : Fin j → Dir3)
    (h : (w (drive j)).StartInvariant) :
    nextWork w a i d (drive j)=(w (drive j)).move i := by
  unfold nextWork
  rw [moves,ite_eq_left rfl]
  exact writeAndMove_readBack_of_startInvariant _ h _

variable (A : TM j) (x : List Bool)
def join (c : Cfg j A.Q) (w : Work j) : Cfg (3+j) (feed A).Q :=
  ⟨some c.state,ready x,w,c.output⟩

theorem staticInput : (ready x).move (idleDir (ready x).read)=ready x :=
  transitionInput_eq_self (Tape.init_ofBool_move_right_read_ne_start x)

variable {t : ℕ} {w : Work j} {c f : Cfg j A.Q}

theorem follow (r : A.reachesIn t c f) (well : c.input.StartInvariant)
    (word : w (drive j)=c.input) (data : ∀ i, w (bank i)=c.work i) :
    ∃ v, (feed A).reachesIn t (join A x c w) (join A x f v) := by
  induction r generalizing w with
  | zero => exact ⟨_,.zero⟩
  | @step c z n f h _ ih =>
    have live := A.state_ne_qhalt_of_step h
    rw [TM.step,ite_eq_right live] at h
    obtain rfl := (Option.some.inj h).symm
    let a := A.δ c.state c.input.read (fun i => (c.work i).read) c.output.read
    let u := nextWork w a.2.1 a.2.2.2.1 a.2.2.2.2.1
    have head : u (drive j)=c.input.move a.2.2.2.1 :=
      (drive_read w _ _ _ (word.symm ▸ well)).trans (congrArg (fun p : Tape => p.move _) word)
    have next (i : Fin j) : u (bank i)=(c.work i).writeAndMove (a.2.1 i).toΓ (a.2.2.2.2.1 i) := by
      unfold u
      rw [bank_read,data]
    obtain ⟨v,path⟩ := ih (well.move _) head next
    refine ⟨v,.step ?_ path⟩
    have eq : (fun i => (w (bank i)).read)=(fun i => (c.work i).read) :=
      funext fun i => by rw [data]
    have active : some c.state≠some A.qhalt := fun e => live (Option.some.inj e)
    simp only [TM.step,feed,join,ite_eq_right active,eq,word,staticInput]
    rfl

def reset (w : Work j) : Work j :=
  fun p => (w p).writeAndMove (readBackWrite (w p).read).toΓ (moveLeftDir (w p).read)

theorem reset_input (y : List Bool) :
    (ready y).writeAndMove (readBackWrite (ready y).read).toΓ (moveLeftDir (ready y).read)=raw y := by
  have ok := Tape.init_ofBool_move_right_read_ne_start y
  rw [writeAndMove_readBack _ ok,moveLeftDir,ite_eq_right ok]
  rfl

theorem replay {y : List Bool} {i o : Tape} (l : Loaded j x y w i o)
    (r : A.reachesIn t (A.initCfg y) f) (stop : A.halted f) :
    ∃ z, (feed A).reachesIn (t+1) ⟨(feed A).qstart,i,w,o⟩ z ∧
      (feed A).halted z ∧ z.input=ready x ∧ z.output=f.output := by
  have boot : (feed A).step ⟨(feed A).qstart,i,w,o⟩=some (join A x (A.initCfg y) (reset w)) := by
    rw [l.orig,l.fresh]
    have live : (none : Option A.Q)≠some A.qhalt := by intro e;cases e
    simp only [TM.step,feed,ite_eq_right live,staticInput,Pace.down]
    rfl
  have start : reset w (drive j)=(A.initCfg y).input := by
    rw [reset,l.virtual,reset_input]
  have empty (p : Fin j) : reset w (bank p)=(A.initCfg y).work p := by
    rw [reset,l.blank,Pace.down]
  obtain ⟨v,path⟩ := follow A x r (Tape.StartInvariant.init_ofBool y) start empty
  exact ⟨_,.step boot path,congrArg some (show f.state=A.qhalt from stop),rfl,rfl⟩

end
end CoastlineQ.Own.Expand
#print axioms CoastlineQ.Own.Expand.replay
