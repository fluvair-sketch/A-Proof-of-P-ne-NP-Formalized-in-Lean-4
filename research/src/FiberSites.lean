import FiberBalance
import TwoLaps

/-! The minimum number of literal defects is one. It can be paid at
either boundary port or at ANY chosen interior equation. A change of
sheet is a different identification. A clean two-sheet lift exists. -/
namespace FiberBalance
open TwistSeal

def empty : Rail := fun _ => false
def lane (s : Bool) : Rail := fun a => a == s
def slot (i : ℤ) (mask : Rail) : Rails := fun j => if j=i then mask else empty

theorem row_slot {n : ℕ} {i : ℤ} (lo : -(n:ℤ) ≤ i) (m : Rail) (k : ℕ) :
    row n (slot i m) k = if i < (k:ℤ)-n then m else empty := by
  induction k with
  | zero =>
    rw [ite_eq_right (by omega)]
    rfl
  | succ k ih =>
    rw [row,ih]
    funext a
    unfold cross slot
    rcases lt_trichotomy i ((k:ℤ)-n) with less | same | more
    · rw [ite_eq_left less,ite_eq_right less.ne.symm,ite_eq_left (by omega)]
      exact Bool.xor_false _
    · rw [ite_eq_right (by omega),ite_eq_left same.symm,ite_eq_left (by omega)]
      exact Bool.false_xor _
    · rw [ite_eq_right (by omega),ite_eq_right more.ne,ite_eq_right (by omega)]
      rfl

theorem at_slot {n : ℕ} {i : ℤ} (lo : -(n:ℤ) ≤ i) (hi : i ≤ n) (m : Rail) :
    accumulated n (slot i m) = m := by
  rw [accumulated,prefixAt,row_slot lo,ite_eq_left (by omega)]

theorem pay_at_seam (n : ℕ) (s : Bool) : Possible n (fun _ => empty) (lane s) := by
  have eq : slot (0:ℤ) empty = fun _ => empty := by funext i;simp [slot]
  rw [← eq,prescribe,bulk,at_slot (by omega) (by omega)]
  cases s <;> rfl

theorem pay_inside (n : ℕ) (i : ℤ) (lo : -(n:ℤ) ≤ i) (hi : i ≤ n) (s : Bool) :
    Possible n (slot i (lane s)) empty := by
  rw [prescribe,bulk,at_slot lo hi]
  cases s <;> rfl

theorem three_errors (n : ℕ) (i : ℤ) (lo : -(n:ℤ) ≤ i) (hi : i ≤ n) (s : Bool) :
    Possible n (slot i (fun _ => true)) (lane s) := by
  rw [prescribe,bulk,at_slot lo hi]
  cases s <;> rfl

/-- Exact one-port failure on a clean interval; a genuine two-sheet
zip can instead satisfy all return equations across DIFFERENT histories. -/
theorem comparison (X : Memory.Table) (n : ℕ) :
    (∃! a, ¬ Memory.closes X n a) ∧
    TwoLaps.zips (TwoLaps.pairOf X) n ∧
    (TwoLaps.pairOf X false).rungs 0 ≠ (TwoLaps.pairOf X true).rungs 0 := by
  refine ⟨?_,TwoLaps.all_radii _ _,?_⟩
  · have eq := Memory.exactly_one X n
    by_cases h : Memory.closes X n false
    · refine ⟨true,eq.mp h,fun a bad => ?_⟩
      cases a
      · exact (bad h).elim
      · rfl
    · refine ⟨false,h,fun a bad => ?_⟩
      cases a
      · rfl
      · exact (h (eq.mpr bad)).elim
  · change X.rungs 0 ≠ (TwoLaps.other X).rungs 0
    rw [TwoLaps.opposite]
    cases X.rungs 0 <;> decide

end FiberBalance
#print axioms FiberBalance.pay_at_seam
#print axioms FiberBalance.pay_inside
#print axioms FiberBalance.three_errors
#print axioms FiberBalance.comparison
