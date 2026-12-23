import TallyLayout
import Complexitylib.Models.TuringMachine.Registers

/-! The unary clock is doubled in each round, keeping a second
temporary unary copy only until the end of that round. -/
namespace KnotRoundTrip.Next.Expo
open Complexity
open Complexity.TM (regCells regTape regCells_one regCells_blank)
open Tally (Act safe apply preserve)
open scoped Classical
noncomputable section

def tape (m j : ℕ) : Tape := ⟨j,regCells m⟩
def ones : Act := (.one,.right)
def erase : Act := (.blank,.left)
def forward : Act := (.one,.right)
def reverse : Act := (.one,.left)
def blank (d : Dir3) : Act := (.blank,d)
def hold (b : Γ) : Act := preserve b .stay

theorem left (m) : (tape m 0).read=Γ.start := rfl
theorem ink {m j : ℕ} (h : j<m) : (tape m (j+1)).read=Γ.one :=
  regCells_one (Nat.succ_pos _) h
theorem endOf (m) : (tape m (m+1)).read=Γ.blank := regCells_blank le_rfl

theorem unchanged (t : Tape) (h : t.read≠Γ.start) : apply t (hold t.read)=t := by
  have a : (Tally.carry t.read).toΓ=t.read := by
    cases e : t.read <;> simp_all only [Tally.carry,Γw.toΓ,not_true_eq_false,ne_eq]
  rw [hold,preserve,apply,safe,ite_eq_right h]
  change t.write (Tally.carry t.read).toΓ=t
  rw [a,Tape.read,Tape.write]
  split
  · rfl
  rw [Function.update_eq_self]

theorem push (m : ℕ) :
    apply (tape m (m+1)) ones = tape (m+1) (m+2) := by
  rw [ones,Tally.force (fun _ => rfl)]
  apply Tape.ext
  · exact congrArg (·+1) (Tape.write_head _ _)
  rw [Tape.writeAndMove,Tape.move_cells,Tape.write,ite_eq_right
    (show (tape m (m+1)).head≠0 from Nat.succ_ne_zero _)]
  change Function.update (regCells m) (m+1) Γ.one=regCells (m+1)
  funext j
  by_cases p : j=m+1
  · subst j;rw [Function.update_self,regCells_one (by omega) (by omega)]
  rw [Function.update_of_ne p]
  simp only [regCells]
  split_ifs <;> first | rfl | omega

theorem pop (m : ℕ) :
    apply (tape (m+1) (m+1)) erase = tape m m := by
  rw [erase,Tally.force (fun h => by rw [ink (Nat.lt_succ_self m)] at h;contradiction)]
  apply Tape.ext
  · exact congrArg (·-1) (Tape.write_head _ _)
  rw [Tape.writeAndMove,Tape.move_cells,Tape.write,ite_eq_right
    (show (tape (m+1) (m+1)).head≠0 from Nat.succ_ne_zero _)]
  change Function.update (regCells (m+1)) (m+1) Γ.blank=regCells m
  funext j
  by_cases p : j=m+1
  · subst j;rw [Function.update_self,regCells_blank le_rfl]
  rw [Function.update_of_ne p]
  simp only [regCells]
  split_ifs <;> first | rfl | omega

theorem go {m j} (h : j<m) (d : Dir3) :
    apply (tape m (j+1)) (.one,d)=(tape m (j+1)).move d := by
  have a : (tape m (j+1)).StartInvariant :=
    ⟨rfl,fun _ v => TM.regCells_ne_start v⟩
  have t := Tally.move a d (fun e => by rw [ink h] at e;contradiction)
  rw [ink h] at t;exact t

theorem backBlank (m : ℕ) :
    apply (tape m (m+1)) (blank .left)=tape m m := by
  have a : (tape m (m+1)).StartInvariant := ⟨rfl,fun _ v => TM.regCells_ne_start v⟩
  have t := Tally.move a .left (fun e => by rw [endOf] at e;contradiction)
  rw [endOf] at t;exact t
theorem parked (m : ℕ) :
    apply (tape m (m+1)) (blank .stay)=tape m (m+1) := by
  have a := unchanged (tape m (m+1)) (by rw [endOf];decide)
  rw [endOf] at a;exact a
theorem start (m : ℕ) (d : Dir3) : apply (tape m 0) (blank d)=tape m 1 := rfl

end
end KnotRoundTrip.Next.Expo
