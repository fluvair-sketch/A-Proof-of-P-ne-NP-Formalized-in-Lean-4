import ThirdWalk
import Complexitylib.Models.TuringMachine.Combinators.Internal.Retarget

/-! Save the original input on an actual extra writable tape at
the very moment each bit is acquired. Return moves only write
back what is already on that tape. On entry into the simulation the
library retargeted machine uses the saved copy as its virtual input. -/
namespace Elevator.Third.Cache
open Complexity
open Walk (board empty turn jump travel travel_blank not_marker)
variable {n : ℕ}
abbrev Q (M : TM n) := Walk.Phase (TM.retargetInput M)

def store (k : Fin 3) (a s : Γ) : Γw := TM.readBackWrite (if k=0 then a else s)
def machine (M : TM n) : TM (n+1) where
  Q := Q M
  qstart := .inl 0
  qhalt := .inr M.qhalt
  δ := fun q a w o => match q with
    | .inl k =>
      let f := Walk.plan (TM.retargetInput M) k a
      (f.1,fun i => if i.val<n then Γw.blank else store k a (w i),
        Γw.blank,turn f.2 a,fun i => turn f.2 (w i),turn f.2 o)
    | .inr r =>
      let f := (TM.retargetInput M).δ r a w o
      (.inr f.1, f.2)
  δ_right_of_start := by
    rintro (k|r) a w o
    · exact ⟨fun h => ite_eq_left (Or.inr h),fun _ h => ite_eq_left (Or.inr h),
        fun h => ite_eq_left (Or.inr h)⟩
    · exact (TM.retargetInput M).δ_right_of_start r a w o

def partialTape (x : Bits) (j : ℕ) : Tape :=
  ⟨j,fun i => if i=0 ∨ i<j then tape x i else Γ.blank⟩

def place (M : TM n) (x : Bits) (q : Q M) (j : ℕ) (c : Tape) : Cfg (n+1) (machine M).Q :=
  ⟨q,board x j,fun i => if i.val<n then empty j else c,empty j⟩

theorem zero (x : Bits) : partialTape x 0=Tape.init [] := by
  refine Tape.ext rfl ?_
  funext j
  cases j with
  | zero => rfl
  | succ j => simp [partialTape]

theorem complete (x : Bits) : partialTape x (x.length+1)=board x (x.length+1) := by
  refine Tape.ext rfl ?_
  funext i
  change (if i=0 ∨ i<x.length+1 then tape x i else Γ.blank)=tape x i
  split
  · rfl
  · rename_i h
    cases i with
    | zero => simp at h
    | succ i =>
      exact (Tape.init_cells_ge (x.map Γ.ofBool) i (by rw [List.length_map];omega)).symm

theorem write (x : Bits) (j : ℕ) :
    (partialTape x j).writeAndMove (store 0 (tape x j) (partialTape x j).read)
      (turn true (partialTape x j).read)=partialTape x (j+1) := by
  have dir : turn true (partialTape x j).read=Dir3.right := ite_eq_left (Or.inl rfl)
  rw [dir,Tape.writeAndMove]
  apply Tape.ext
  · exact congrArg Nat.succ (Tape.write_head _ _)
  · rw [Tape.move_cells]
    funext i
    by_cases no : j=0
    · subst j
      simp only [Tape.write,partialTape,ite_true]
      simp only [show (i=0 ∨ i<0)=(i=0 ∨ i<0+1) by apply propext;omega]
    · rw [Tape.write,ite_eq_right (show (partialTape x j).head≠0 from no)]
      have val : (store 0 (tape x j) (partialTape x j).read).toΓ=tape x j :=
        TM.toΓ_readBackWrite_of_ne_start (not_marker x (Nat.pos_of_ne_zero no))
      change Function.update (partialTape x j).cells j _ i = _
      rw [val]
      by_cases same : i=j
      · subst i
        rw [Function.update_self]
        simp [partialTape]
      · rw [Function.update_of_ne same]
        simp only [partialTape,show (i=0 ∨ i<j)=(i=0 ∨ i<j+1) by apply propext;omega]

theorem retreat (x : Bits) (j : ℕ) (d : Bool) (k : Fin 3) (back : d=false → 0<j) :
    (board x j).writeAndMove (store k (tape x j) (board x j).read)
      (turn d (board x j).read)=board x (jump j d) := by
  have h : store k (tape x j) (board x j).read=TM.readBackWrite (board x j).read := by
    change TM.readBackWrite (if k=0 then tape x j else tape x j)=TM.readBackWrite (tape x j)
    simp
  rw [h]
  by_cases z : j=0
  · rw [Tape.writeAndMove,Tape.write,ite_eq_left (show (board x j).head=0 from z)]
    exact travel x j d back
  · rw [TM.writeAndMove_readBack _ (show (board x j).read≠Γ.start from not_marker x (Nat.pos_of_ne_zero z))]
    exact travel x j d back

variable (M : TM n) (x : Bits)
theorem move (i : Fin 3) (j : ℕ) {d : Bool} {q : Q M} {c c' : Tape}
    (p : Walk.plan (TM.retargetInput M) i (tape x j)=(q,d)) (back : d=false → 0<j)
    (copy : c.writeAndMove (store i (tape x j) c.read) (turn d c.read)=c') :
    (machine M).step (place M x (.inl i) j c)=some (place M x q (jump j d) c') := by
  rw [TM.step,ite_eq_right (show (place M x (.inl i) j c).state≠(machine M).qhalt by
    change (Sum.inl i : Q M)≠Sum.inr M.qhalt;intro e;cases e)]
  apply congrArg some
  refine Cfg.ext ?_ ?_ ?_ ?_
  · exact congrArg Prod.fst p
  · change (board x j).move (turn (Walk.plan (TM.retargetInput M) i (tape x j)).2 (tape x j))=_
    rw [p];exact travel x j d back
  · funext l
    let z := if l.val<n then empty j else c
    change z.writeAndMove (Γw.toΓ (if l.val<n then Γw.blank else store i (tape x j) z.read))
      (turn (Walk.plan (TM.retargetInput M) i (tape x j)).2 z.read)=
        if l.val<n then empty (jump j d) else c'
    rw [p]
    by_cases inner : l.val<n
    · simp only [z,inner,ite_true]
      exact travel_blank j d back
    · simp only [z,inner,ite_false];exact copy
  · change (empty j).writeAndMove Γ.blank (turn (Walk.plan (TM.retargetInput M) i (tape x j)).2 (empty j).read)=_
    rw [p];exact travel_blank j d back

end Elevator.Third.Cache
#print axioms Elevator.Third.Cache.write
#print axioms Elevator.Third.Cache.move
