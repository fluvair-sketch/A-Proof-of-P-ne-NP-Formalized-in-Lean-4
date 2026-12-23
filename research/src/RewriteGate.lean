import Calibrate

/-! # A relative comparison is itself the next reversible work bit

Time runs from left to right. The work comparison is j XOR k. Neither
address has access to the absolute choice of page. The two reads of A
sandwich an edit of that comparison by B, followed by exact rollback.
-/
namespace RewriteGate
open Calibrate
variable {I : Type} [DecidableEq I]

structure Spare (g : Gate I) where
  wire : I
  fresh : wire ≠ g.dst
  left : wire ≠ g.left
  right : wire ≠ g.right

variable {g : Gate I}

def a (s : Spare g) : Gate I := ⟨g.dst,s.wire,g.left,Ne.symm s.fresh,g.dl,s.left⟩
def b (s : Spare g) : Gate I := ⟨s.wire,g.left,g.right,s.left,s.right,g.lr⟩
def cross (s : Spare g) := [a s,b s,a s,b s]
def cancel (s : Spare g) := [a s,a s,b s,b s]

omit [DecidableEq I] in
theorem balanced (s : Spare g) : (cross s).Perm (cancel s) :=
  List.Perm.cons _ (List.Perm.swap _ _ _)

theorem idle (s : Spare g) (p : Calibrate.Vector I) : play p (cancel s) = p := by
  change step (step (step (step p (a s)) (a s)) (b s)) (b s) = p
  rw [back,back]

def work (s : Spare g) (p : Calibrate.Vector I) := read p s.wire g.left

theorem first_read (s : Spare g) (p : Calibrate.Vector I) :
    work s (step p (a s)) = work s p := by
  simp [work,Calibrate.read,step,a,s.fresh,g.dl.symm]

theorem edit (s : Spare g) (p : Calibrate.Vector I) :
    work s (step p (b s)) = (work s p ^^ select p g) := by
  have h : ∀ x y z : Bool, ((x ^^ z) ^^ y) = ((x ^^ y) ^^ z) := by decide
  have l : step p (b s) s.wire = (p s.wire ^^ select p g) := ite_eq_left rfl
  have r : step p (b s) g.left = p g.left := ite_eq_right s.left.symm
  unfold work Calibrate.read
  rw [l,r,h]

theorem unchanged (s : Spare g) (p : Calibrate.Vector I) :
    select (step p (a s)) g = select p g := by
  simp [select,Calibrate.read,step,a,g.dl.symm,g.dr.symm]

theorem middle (s : Spare g) (p : Calibrate.Vector I) :
    work s (step (step p (a s)) (b s)) = (work s p ^^ select p g) := by
  rw [edit,first_read,unchanged]

theorem implements (s : Spare g) (p : Calibrate.Vector I) :
    play p (cross s) = step p g := by
  let u := step p (a s)
  let v := step u (b s)
  let w := step v (a s)
  have vb (x : Calibrate.Vector I) : select x (b s) = select x g := rfl
  have va (x : Calibrate.Vector I) : select x (a s) = !work s x := rfl
  have pv : select v g = select p g := by
    change select (step u (b s)) g = _
    rw [← vb,guards,vb];exact unchanged s p
  have pw : select w g = select p g := (unchanged s v).trans pv
  have key : work s v = (work s p ^^ select p g) := middle s p
  have bit : ∀ x y z : Bool, ((x ^^ !y) ^^ !(y ^^ z)) = (x ^^ z) := by decide
  funext i
  change step w (b s) i = step p g i
  by_cases d : i=g.dst
  · subst i
    have e : step w (b s) g.dst = w g.dst := ite_eq_right s.fresh.symm
    have f : v g.dst = u g.dst := ite_eq_right s.fresh.symm
    rw [e,show w g.dst = (v g.dst ^^ select v (a s)) from ite_eq_left rfl,
      f,show u g.dst = (p g.dst ^^ select p (a s)) from ite_eq_left rfl,
      va,va,key,bit,step,ite_eq_left rfl]
  · have ew : w i = v i := ite_eq_right d
    have eu : u i = p i := ite_eq_right d
    have eb : select w (b s) = select u (b s) := pw.trans (unchanged s p).symm
    change (if i=s.wire then w i ^^ select w (b s) else w i) = _
    rw [ew,eb,show step p g i = p i from ite_eq_right d]
    have e := congrFun (back u (b s)) i
    have keep : select v (b s) = select u (b s) := guards u (b s)
    change (if i=s.wire then v i ^^ select v (b s) else v i) = u i at e
    rw [keep] at e
    exact e.trans eu

theorem restore (s : Spare g) (p : Calibrate.Vector I) :
    work s (play p (cross s)) = work s p := by
  rw [implements];simp [work,Calibrate.read,step,s.fresh,g.dl.symm]

theorem clash (s : Spare g) (p : Calibrate.Vector I) :
    play p (cross s) ≠ play p (cancel s) ↔ read p g.left g.right = false := by
  rw [idle,implements]
  constructor
  · intro diff
    cases h : read p g.left g.right
    · rfl
    · apply False.elim;apply diff;funext i;simp [step,select,h]
  · intro h eq
    have d := congrFun eq g.dst
    simp [step,select,h] at d
end RewriteGate
