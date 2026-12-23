import Complexitylib.Models.TuringMachine.Oracle
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-! An ordinary preprocessor writes a word of variable length.
An extra work tape receives alternating bits of that word and
the tally oracle table. A second ordinary machine decides on this
clean input. All these operations will use a single OracleTM. -/
namespace KnotRoundTrip.Next.Tally
open Complexity
open scoped Classical
noncomputable section

abbrev W := List Bool
inductive Port (r k : ℕ) where
  | initial (i : Fin r)
  | buffer
  | line
  | finalWork (i : Fin k)
  deriving DecidableEq, Fintype

abbrev count (r k : ℕ) := Fintype.card (Port r k)
def atPort (r k : ℕ) := Fintype.equivFin (Port r k)

structure Storage (r k : ℕ) (V : Type) where
  first : Fin r → V
  buffer : V
  line : V
  last : Fin k → V

variable {r k : ℕ} {V H : Type}

def readPort (f : Storage r k V) : Port r k → V
  | .initial i => f.first i
  | .buffer => f.buffer
  | .line => f.line
  | .finalWork i => f.last i

def bundled (f : Storage r k V) (j : Fin (count r k)) :=
  readPort f ((atPort r k).symm j)
def slots {r k : ℕ} (f : Fin (count r k) → V) : Storage r k V :=
  ⟨fun i => f (atPort _ _ (.initial i)),f (atPort _ _ .buffer),
    f (atPort _ _ .line),fun i => f (atPort _ _ (.finalWork i))⟩

theorem slot_at (f : Fin (count r k) → V) (i : Port r k) :
    readPort (slots f) i=f (atPort _ _ i) := by cases i <;> rfl
theorem bundling (f : Storage r k V) : slots (bundled f)=f := by
  simp [slots,bundled,readPort]

def reads (f : Storage r k Tape) : Storage r k Γ :=
  ⟨fun i => (f.first i).read,f.buffer.read,f.line.read,fun i => (f.last i).read⟩
theorem slots_read (f : Storage r k Tape) :
    slots (fun i => (bundled f i).read)=reads f := by
  simp [slots,bundled,readPort,reads]

abbrev Act := Γw × Dir3
def carry (a : Γ) : Γw := match a with
  | .one => .one
  | .zero => .zero
  | _ => .blank

def safe (m : Γ) (d : Dir3) := if m=Γ.start then Dir3.right else d
def apply (t : Tape) (a : Act) := t.writeAndMove a.1.toΓ (safe t.read a.2)
def advance (w : Storage r k Tape) (a : Storage r k Act) : Storage r k Tape :=
  ⟨fun i => apply (w.first i) (a.first i),apply w.buffer a.buffer,apply w.line a.line,
    fun i => apply (w.last i) (a.last i)⟩

theorem bundled_step (w : Storage r k Tape) (a : Storage r k Act) :
    (fun i => apply (bundled w i) (bundled a i))=bundled (advance w a) := by
  funext j
  unfold bundled
  cases (atPort r k).symm j <;> rfl

structure Op (r k : ℕ) (H : Type) where
  state : H
  input : Dir3
  query : Act
  work : Storage r k Act
  output : Act

def assemble (a : Op r k H) (i q : Γ) (w : Fin (count r k) → Γ) (o : Γ) :
    OracleLocalTransition (count r k) H where
  nextState := a.state
  queryWrite := a.query.1
  workWrites := fun j => (bundled a.work j).1
  outputWrite := a.output.1
  inputDir := safe i a.input
  queryDir := safe q a.query.2
  workDirs := fun j => safe (w j) (bundled a.work j).2
  outputDir := safe o a.output.2

def place (s : H) (i q : Tape) (w : Storage r k Tape) (o : Tape) :
    OracleCfg (count r k) H := ⟨s,i,q,bundled w,o⟩

inductive State (Q R : Type) where
  | load (q : Q)
  | rewind
  | copy
  | ask
  | got (b : Bool)
  | retreat
  | prepare
  | run (s : R)
  deriving DecidableEq, Fintype

def branch {Q R : Type} : State Q R → Option (State Q R × State Q R)
  | .ask => some (.got true,.got false)
  | _ => none

def idle : Act := (.blank,.stay)
def burn : Act := (.blank,.right)
def back : Act := (.blank,.left)
def preserve (a : Γ) (d : Dir3) : Act := (carry a,d)

theorem force {t : Tape} {a : Γw} {d : Dir3}
    (h : t.read=Γ.start → d=Dir3.right) :
    apply t (a,d)=t.writeAndMove a.toΓ d := by
  unfold apply safe;dsimp only
  split
  · rename_i e;rw [h e]
  rfl

theorem kept {t : Tape} (h : t.StartInvariant) : t.write (carry t.read).toΓ=t := by
  by_cases k : t.head=0
  · rw [Tape.write,ite_eq_left k]
  have m := h.read_ne_start (by omega)
  have a : (carry t.read).toΓ=t.read := by
    cases e : t.read <;> simp_all only [carry,Γw.toΓ,ne_eq,not_true_eq_false]
  rw [Tape.write,ite_eq_right k,a]
  change { t with cells:=Function.update t.cells t.head (t.cells t.head)}=t
  rw [Function.update_eq_self]

theorem move {t : Tape} (p : t.StartInvariant) (d : Dir3)
    (h : t.read=Γ.start → d=Dir3.right) :
    apply t (preserve t.read d)=t.move d := by
  rw [preserve,force h,Tape.writeAndMove,kept p]

def bank := (Tape.init []).move .right
def reserve (o : Tape) := o=Tape.init [] ∨ o=bank
theorem parked {t : Tape} (p : reserve t) : apply t idle=bank := by
  rcases p with rfl|rfl
  · rfl
  exact move (Tape.StartInvariant.init_nil.move .right) .stay (by intro e;contradiction)

end
end KnotRoundTrip.Next.Tally
