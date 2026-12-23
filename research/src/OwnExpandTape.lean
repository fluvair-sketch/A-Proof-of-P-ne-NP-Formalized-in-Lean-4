import OwnPace
import Complexitylib.Models.TuringMachine.Tape.Encoding
import Mathlib.Tactic.DeriveFintype

/-! Two unary registers suffice to double the number of suffix bits.
All tape operations below are ordinary four-symbol TM actions. -/
namespace CoastlineQ.Own.Expand
open Complexity Complexity.TM
open Pace (raw ready parked)
open scoped Classical
noncomputable section

def page (c : ℕ) (x : List Bool) := pair x (List.replicate (2^(x.length/c)) false)
theorem left (c : ℕ) (x : List Bool) : pairFst (page c x)=x := pairFst_pair _ _
theorem size (c : ℕ) (x : List Bool) :
    (page c x).length=2*x.length+2+2^(x.length/c) := by simp [page]

abbrev Op := Option Γw × Dir3
def hold : Op := (none,.stay)
def back : Op := (none,.left)
def erase : Op := (some .blank,.stay)
def put (b : Bool) : Op := (some (Γw.ofBool b),.right)
def copy (s : Γ) : Op := (some (readBackWrite s),.right)
def mark : Op := (some .one,.right)

def guardDir (s : Γ) (d : Dir3) := if s=Γ.start then Dir3.right else d
def write (a : Op) (s : Γ) := a.1.getD (readBackWrite s)
def use (a : Op) (t : Tape) :=
  t.writeAndMove (write a t.read).toΓ (guardDir t.read a.2)
def go (d : Dir3) (t : Tape) := t.move (guardDir t.read d)

def tape (x : List Bool) (p : ℕ) : Tape := ⟨p,(raw x).cells⟩
def pen (x : List Bool) : Tape := tape x (x.length+1)
def tall (m : ℕ) : Tape := ⟨m+1,regCells m⟩
def top (m : ℕ) : Tape := ⟨m,regCells m⟩

theorem tall_empty : tall 0=parked := by
  refine Tape.ext rfl ?_
  funext n
  cases n with
  | zero => rfl
  | succ p => exact (regCells_blank (v:=0) (j:=p+1) (by omega)).trans (Tape.init_nil_cells_succ p).symm

theorem hold_same {t : Tape} (h : t.read≠Γ.start) : use hold t=t := by
  change t.writeAndMove (readBackWrite t.read).toΓ (guardDir t.read .stay)=t
  rw [guardDir,ite_eq_right h,writeAndMove_readBack _ h]
  rfl

theorem tall_hold (m : ℕ) : use hold (tall m)=tall m :=
  hold_same (regCells_ne_start (by omega : 1≤m+1))

theorem pen_hold (x : List Bool) : use hold (pen x)=pen x :=
  hold_same (Tape.init_ofBool_cells_ne_start x _ (Nat.succ_pos _))

theorem tall_back (m : ℕ) : use back (tall m)=top m := by
  have h : (tall m).read≠Γ.start := regCells_ne_start (Nat.succ_pos _)
  change (tall m).writeAndMove (readBackWrite (tall m).read).toΓ (guardDir (tall m).read .left)=_
  rw [guardDir,ite_eq_right h,writeAndMove_readBack _ h]
  rfl

theorem guard_right (s : Γ) : guardDir s .right=.right := by
  unfold guardDir
  split <;> rfl

theorem tall_more (m : ℕ) : use mark (tall m)=tall (m+1) := by
  change (tall m).writeAndMove Γ.one (guardDir (tall m).read .right)=_
  simp only [guard_right,Tape.writeAndMove,Tape.move,Tape.write,tall,Nat.succ_ne_zero,
    ite_false,regCells_update_succ]

theorem top_less (m : ℕ) : use erase (top (m+1))=tall m := by
  have h : (top (m+1)).read≠Γ.start := regCells_ne_start (Nat.succ_pos _)
  change (top (m+1)).writeAndMove Γ.blank (guardDir (top (m+1)).read .stay)=_
  rw [guardDir,ite_eq_right h]
  simp only [Tape.writeAndMove,Tape.move,Tape.write,top,tall,Nat.succ_ne_zero,ite_false,
    regCells_update_blank_succ]

theorem top_reset : use hold (top 0)=tall 0 := rfl

theorem pen_prefix (x : List Bool) : (pen x).HasBinaryPrefix x :=
  ⟨rfl,Tape.init_ofBool_cells_lt x,Tape.init_ofBool_cells_ge x⟩

theorem append (x : List Bool) (b : Bool) : use (put b) (pen x)=pen (x++[b]) := by
  have hit : use (put b) (pen x)=(pen x).writeAndMove (Γ.ofBool b) .right := by
    simp only [use,put,guard_right]
    cases b <;> rfl
  rw [hit]
  have h := Tape.hasBinaryPrefix_write_bit b (pen_prefix x)
  have z := Tape.hasBinaryPrefix_write_bit_cell0 b (pen_prefix x) rfl
  exact Tape.ext h.1 (h.cells_eq_init z)

theorem copy_bit (b : Bool) : copy (Γ.ofBool b)=put b := by cases b <;> rfl

theorem progress (x : List Bool) (p : ℕ) :
    go .right (tape x p)=tape x (p+1) := by
  simp only [go,guardDir,ite_self]
  rfl
theorem steady (x : List Bool) (p : ℕ) :
    go .stay (tape x (p+1))=tape x (p+1) := by
  have h : (tape x (p+1)).read≠Γ.start :=
    Tape.init_ofBool_cells_ne_start x _ (Nat.succ_pos _)
  rw [go,guardDir,ite_eq_right h]
  rfl
theorem retreat (x : List Bool) (p : ℕ) :
    go .left (tape x (p+1))=tape x p := by
  have h : (tape x (p+1)).read≠Γ.start :=
    Tape.init_ofBool_cells_ne_start x _ (Nat.succ_pos _)
  rw [go,guardDir,ite_eq_right h]
  rfl
theorem rewind (x : List Bool) (p : ℕ) :
    use back (tape x (p+1))=tape x p := by
  have h : (tape x (p+1)).read≠Γ.start :=
    Tape.init_ofBool_cells_ne_start x _ (Nat.succ_pos _)
  change (tape x (p+1)).writeAndMove (readBackWrite (tape x (p+1)).read).toΓ
    (guardDir (tape x (p+1)).read .left)=_
  rw [writeAndMove_readBack _ h]
  exact retreat _ _

end
end CoastlineQ.Own.Expand
#print axioms CoastlineQ.Own.Expand.append
#print axioms CoastlineQ.Own.Expand.tall_more
