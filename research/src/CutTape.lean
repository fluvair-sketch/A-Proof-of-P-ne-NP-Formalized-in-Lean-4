import CutSkeleton
import ISeam
import CutBoard

/-! A literal printed instance, with an interval of 4n+3 possible
cuts.  There is no special input tape and the direction of travel
is not specified. We reuse the old two-way physical splicing lemma. -/
namespace Elevator.Horizontal
open Complexity Finset KnotRoundTrip.Next
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
variable {n : ℕ}

def print (h : Bits) (u v : Data n) := pair h (Middle.jobs true (lcol u) (rcol v))
def N (h : Bits) (n : ℕ) := 2*h.length+8+12*n
def count (n : ℕ) := 4*n+3
def doubled (x : Bits) := x.flatMap fun b => [b,b]
def before (h : Bits) (u : Data n) := delimit h ++ delimit [true] ++ doubled (pack u)
def middle (n : ℕ) := doubled (List.replicate (2*n) false) ++ [false,true]
def offset (h : Bits) (n : ℕ) := 2*h.length+6+4*n
def cut (h : Bits) (n : ℕ) (i : Fin (count n)) : ℤ := ↑(offset h n+i.val)

def family (h : Bits) (L : Language) (n : ℕ) :=
  ∀ u v : Data n, print h u v∈L ↔ u=v
def visible := Middle.wire Middle.both
def raw := Middle.originalBoard false

theorem both_models (n : ℕ) :
    family visible Middle.language n ∧ N visible n=12*n+12 ∧
    family raw Middle.original n ∧ N raw n=12*n+174 := by
  have l : visible.length=2 := rfl
  have a : raw.length=83 := by
    rw [raw,Middle.originalBoard,pair_length,(Middle.old_shape _).2];rfl
  exact ⟨fun _ _ => iff_equal _ _,by rw [N,l];omega,
    fun _ _ => (same_instance _ _).2.1,by rw [N,a];omega⟩

theorem dlen (x : Bits) : (doubled x).length=2*x.length := by
  have h := delimit_length x
  change (doubled x++[false,true]).length=2*x.length+2 at h
  simp only [List.length_append,List.length_cons,List.length_nil] at h
  omega
theorem length (h : Bits) (u v : Data n) : (print h u v).length=N h n := by
  simp only [print,Middle.jobs,pair_length,List.length_cons,List.length_nil,
    len_left,len_right,N];omega
theorem first_len (h : Bits) (u : Data n) : (before h u).length = offset h n := by
  simp only [before,offset,List.length_append,delimit_length,dlen,pack_length,List.length_cons,List.length_nil]
  omega

theorem pieces (h : Bits) (u v : Data n) :
    print h u v = before h u ++ (middle n ++ rcol v) := by
  simp only [print,before,lcol,Middle.jobs,pair,delimit,middle,doubled,List.flatMap_append,List.append_assoc]

theorem injective (h : Bits) (n : ℕ) : Function.Injective (cut h n) := by
  intro i j eq
  change ((offset h n+i.val : ℕ):ℤ)=((offset h n+j.val : ℕ):ℤ) at eq
  exact Fin.ext (by omega)

theorem paste (P : OneHead) (h : Bits) (u v : Data n) (i : Fin (count n)) :
    Tape.Mix P (cut h n i) true (P.start (print h u u)) (P.start (print h v v))
      (P.start (print h u v)) := by
  rw [pieces,pieces,pieces]
  apply Floor.mix_tape P (before h u) (before h v) (middle n) (rcol u) (rcol v) (offset h n+i.val)
  · rw [first_len,first_len]
  · rw [first_len];omega
  · rw [List.length_append,first_len,middle,List.length_append,dlen,List.length_replicate]
    have := i.isLt
    unfold count at this
    simp only [List.length_cons,List.length_nil];omega

/-- Standard simulation reports nonmembership as true. Complement
only the result bit for the two-way splicing argument and prove
equality of every actual crossing sequence. -/
def flipResult (P : OneHead) : OneHead := {P with result:=fun q => (P.result q).map Bool.not}
def copy (P : OneHead) (x : P.Config) : (flipResult P).Config :=
  ⟨x.control,x.pos,x.label,x.tape⟩

theorem step (P : OneHead) (x : P.Config) :
    (flipResult P).next (copy P x) = copy P (P.next x) := by
  have a : (flipResult P).action (copy P x)=P.action x := by
    simp only [OneHead.action,OneHead.tick,flipResult,copy]
    cases P.result x.control <;> rfl
  rw [OneHead.next,a];rfl

theorem travel (P : OneHead) (x : P.Config) (t : ℕ) :
    orbit (flipResult P).next t (copy P x)=copy P (orbit P.next t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [orbit,step,ih,orbit]

theorem same_trail (P : OneHead) (x : P.Config) (j : ℤ) (t : ℕ) :
    Tape.trail (flipResult P) j t (copy P x)=Tape.trail P j t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Tape.trail,step,ih,Tape.trail]
    rfl

def positive (P : OneHead) (x : Bits) (t : ℕ) :=
  P.result (orbit P.next t (P.start x)).control=some false
theorem normal (P : OneHead) (w : Bits) (t : ℕ) :
    Tape.accepts (flipResult P) ((flipResult P).start w) t ↔ positive P w t := by
  change (flipResult P).result (orbit (flipResult P).next t (copy P (P.start w))).control=_ ↔ _
  rw [travel]
  change (P.result (orbit P.next t (P.start w)).control).map Bool.not=some true ↔
    P.result (orbit P.next t (P.start w)).control=some false
  cases P.result (orbit P.next t (P.start w)).control with
  | none => decide
  | some x => cases x <;> decide

structure Correct (P : OneHead) (h : Bits) (t : Data n → ℕ) : Prop where
  diag (u) : positive P (print h u u) (t u)
  off (u v : Data n) (r) : positive P (print h u v) r → u=v

def record (P : OneHead) (h : Bits) (t : Data n → ℕ)
    (i : Fin (count n)) (u : Data n) :=
  Tape.trail P (cut h n i) (t u) (P.start (print h u u))

theorem independent {P : OneHead} {h : Bits} {t : Data n → ℕ} (ok : Correct P h t)
    (i : Fin (count n)) : Inside.Coding.independent (record P h t i) := by
  intro u v e
  have initial (x) : Tape.accepts (flipResult P) ((flipResult P).start (print h x x)) (t x) :=
    (normal P _ _).mpr (ok.diag _)
  unfold record at e
  rw [← same_trail P (P.start (print h u u)),← same_trail P (P.start (print h v v))] at e
  rcases Tape.initial_splice (paste (flipResult P) h u v i) (paste (flipResult P) h v u i)
    (initial u) (initial v) e with ⟨r,x⟩|⟨r,x⟩
  · exact ok.off u v r ((normal P _ _).mp x)
  · exact (ok.off v u r ((normal P _ _).mp x)).symm

end
end Elevator.Horizontal
#print axioms Elevator.Horizontal.both_models
#print axioms Elevator.Horizontal.same_trail
#print axioms Elevator.Horizontal.independent
