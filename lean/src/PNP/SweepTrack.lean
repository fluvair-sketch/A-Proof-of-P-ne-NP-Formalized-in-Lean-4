import PNP.SweepBase

/-! Erasing and then depositing a single head marker implements a tape edit. -/
namespace PNP.Sweep
open Complexity

theorem edit_head (t : Tape) (w : Option Γ) (d : Dir3) :
    (edit t w d).head = motion t.head d := by
  cases w <;> cases d <;> simp only [edit, Tape.move, Tape.write_head, motion]

/-- Before deposit, the selected lane already has its final symbols but no marker. -/
private theorem erased_lane (ts : Tracks) (l : Lane) (w : Option Γ) (d : Dir3) (i : ℕ) :
    erased ts l w i l = ((edit (ts l) w d).cells i, false) := by
  by_cases hi : i = (ts l).head
  · subst i
    cases w with
    | none => simp [erased, erase, pack, edit, Tape.move_cells]
    | some s =>
      by_cases hz : (ts l).head = 0 <;>
        simp [erased, erase, pack, edit, Tape.move_cells, Tape.write, hz]
  · simp only [erased, Function.update_of_ne hi, pack]
    cases w with
    | none => simp [edit, Tape.move_cells, hi]
    | some s =>
      simp only [edit, Tape.move_cells, Tape.write]
      split <;> simp [hi]

/-- A different lane retains both its symbol and its marker, even at the old head. -/
private theorem erased_other (ts : Tracks) (l : Lane) (w : Option Γ) {k : Lane}
    (hk : k ≠ l) (i : ℕ) : erased ts l w i k = pack ts i k := by
  by_cases hi : i = (ts l).head
  · subst i
    simp [erased, erase, hk]
  · simp [erased, hi]

theorem deposit_erased (ts : Tracks) (l : Lane) (w : Option Γ) (d : Dir3) :
    let j := motion (ts l).head d
    Function.update (erased ts l w) j (deposit (erased ts l w j) l) = pack (edited ts l w d) := by
  dsimp only
  funext i k
  by_cases hk : k = l
  · subst k
    by_cases hi : i = motion (ts l).head d
    · subst i
      simp [deposit, erased_lane ts l w d, pack, edited, edit_head]
    · simp [hi, erased_lane ts l w d, pack, edited, edit_head]
  · by_cases hi : i = motion (ts l).head d
    · subst i
      simp [deposit, hk, erased_other ts l w hk, pack, edited]
    · simp [hi, hk, erased_other ts l w hk, pack, edited]

theorem edit_read (ts : Tracks) (l : Lane) : edited ts l none .stay = ts := by
  funext k
  by_cases hk : k = l
  · subst k
    simp [edited, edit, Tape.move]
  · simp [edited, hk]

end PNP.Sweep
