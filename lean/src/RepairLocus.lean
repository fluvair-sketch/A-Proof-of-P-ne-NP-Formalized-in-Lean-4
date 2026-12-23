import SelfClock
import ReadCommit
import BatchLoom

/-! # The repaired bit as a reverse test on the original query

The first input is a fixed, actually run, bounded repertoire. The second
is a checked candidate. Only the external test may quantify that candidate.
A bit already known to be a complete repair cannot be used for free.
-/
namespace RepairLocus
open PNP LivePairs FixedTests Palette TrueFlag SelfClock
open scoped Classical
noncomputable section
abbrev Word := List Bool

def old (k n : ℕ) (q : Query) := decide (packed q ∈ Recovery.Win (menu k) (n+1))

def incoming (q : Query) (w : Word) := decide (Follow.Ext q w)

def split (x : Four) (h l : Bool) := diff x ((advance l)^[120] (x,h)).1 = 1

theorem effect (x : Four) (h l : Bool) : split x h l ↔ h=false ∧ l=true := by
  have rule := (echo x h l).2
  by_cases e : h=false ∧ l=true
  · rw [ite_eq_left e] at rule;exact iff_of_true rule e
  · rw [ite_eq_right e] at rule
    unfold split;rw [rule];simp [diff,e]

theorem original (x : Four) (k n : ℕ) (q : Query) (w : Word) :
    split x (old k n q) (incoming q w) ↔
      packed q ∉ Recovery.Win (menu k) (n+1) ∧ Follow.Ext q w := by
  rw [effect];simp [old,incoming]

theorem all_legal (x : Four) (k n : ℕ) (q : Query) (u v : Word)
    (a : Follow.Ext q u) (b : Follow.Ext q v) :
    split x (old k n q) (incoming q u) ↔ split x (old k n q) (incoming q v) := by
  rw [original,original];simp [a,b]

theorem one_budget (x : Four) (k n : ℕ) :
    (∃ q w, split x (old k n q) (incoming q w)) ↔ PositiveTest.Miss k n := by
  constructor
  · rintro ⟨q,w,e⟩
    have a := (original x k n q w).mp e
    exact ⟨q,⟨w,a.2⟩,a.1⟩
  · rintro ⟨q,⟨w,p⟩,no⟩
    exact ⟨q,w,(original _ _ _ _ _).mpr ⟨no,p⟩⟩

theorem boundary (x : Four) (rounds : ℕ → ℕ) : ArithmeticTransfer.SourceTransfer ↔
    ∀ k, ∃ q w, split x (old k (rounds k) q) (incoming q w) := by
  rw [PositiveTest.criterion rounds];simp_rw [one_budget]

/-- Covered records really do solve the input. The new witness is not
required to follow the path chosen by a successful old table. -/
theorem covered (k n : ℕ) (q : Query) (h : old k n q=true) : yes q :=
  FirstLoss.sound _ _ _ (of_decide_eq_true h)

/-- As soon as the proposed answer has also been credited to the original
batch, the same comparison can no longer mark a loss. -/
theorem already (x : Four) (k n : ℕ) (q : Query) (w : Word) :
    ¬split x (old k n q || incoming q w) (incoming q w) := by
  rw [effect];cases incoming q w <;> simp

/-- The previous slot-zero rule is literally the root verdict on a
forced-zero fork. There is no such identification without that premise. -/
theorem forced_zero {q : Query} (only : LiveFork.Forced q false) (s : List Word) :
    hit (fun w => Follow.Ext q w ∧ q.2++[false] <+: w) s = hit (Follow.Ext q) s :=
  exclusive _ _ _ (fun w hw => LiveFork.all_extensions only w hw.1 hw.2)
end
end RepairLocus
