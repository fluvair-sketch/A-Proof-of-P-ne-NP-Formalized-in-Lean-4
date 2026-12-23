import Shutters
import Bisect

/-!
# Calibration of two independently usable page flips

Neither flip is allowed to know the OR of the tape. In a simultaneous
coloring the difference of the two starts and the difference of the two
stops are both forced. The coloring itself is neither unique nor anchored.
-/
namespace Calibration
open Shutters
open Node
open scoped Classical

abbrev Ink := Node → Bool

def Correct (N : ℕ) (hit : ℕ → Bool) (c : Ink) :=
  ∀ x, Good N x → ∀ b, c (flip N hit b x) = !(c x)

def live (N : ℕ) (hit : ℕ → Bool) := ∃ i < N, hit i = true

def contrast (c : Ink) (i : ℕ) (a : Bool) := c (port i a false) ^^ c (port i a true)

def drift (c : Ink) (i : ℕ) := c (port i false false) ^^ c (port i true false)

def opening (c : Ink) := c (start false) ^^ c (start true)
def ending (c : Ink) := c (stop false) ^^ c (stop true)

private theorem both_neg : ∀ x y : Bool, ((!x) ^^ (!y)) = (x ^^ y) := by decide
private theorem xor_iff : ∀ x y : Bool, (x ^^ y) = true ↔ x ≠ y := by decide

namespace Correct
variable {N : ℕ} {hit : ℕ → Bool} {c : Ink} (h : Correct N hit c)
include h

theorem at_start (a u : Bool) : c (port 0 a u) = !c (start u) := by
  have e := h (start u) (by simp [Good]) (!a)
  simpa [Shutters.flip] using e

theorem at_stop (a u : Bool) : c (port N a u) = !c (stop (u ^^ a)) := by
  have e := h (stop (u ^^ a)) (by simp [Good]) a
  cases a <;> cases u <;> simpa [Shutters.flip] using e

theorem bridge {i : ℕ} (hi : i<N) (a u : Bool) :
    c (port (i+1) a u) = !c (gap i a u) := by
  have e := h (gap i a u) (by simpa [Good] using hi) (!a)
  cases a <;> simpa [Shutters.flip] using e

theorem clear {i : ℕ} (hi : i<N) (miss : hit i = false) (a u : Bool) :
    c (port (i+1) a u) = c (port i a u) := by
  have e := h (port i a u) (by simpa [Good] using hi.le) a
  have j : c (gap i a u) = !c (port i a u) := by simpa [Shutters.flip,hi.ne,hi,miss] using e
  rw [bridge h hi,j,Bool.not_not]

theorem marked {i : ℕ} (hi : i<N) (yes : hit i = true) (a : Bool) :
    contrast c i a = true ∧ contrast c (i+1) a = true := by
  have p : c (port i a true) = !c (port i a false) := by
    simpa [Shutters.flip,yes,hi.ne,hi] using h (port i a false) (by simpa [Good] using hi.le) a
  have g : c (gap i a true) = !c (gap i a false) := by
    simpa [Shutters.flip,yes] using h (gap i a false) (by simpa [Good] using hi) a
  simp only [contrast,p,bridge h hi,g,both_neg]
  simp

theorem flat {i : ℕ} (hi : i ≤ N) (a : Bool) : contrast c i a = opening c := by
  induction i with
  | zero => rw [contrast,at_start h,at_start h,both_neg];rfl
  | succ i ih =>
    have lt : i < N := hi
    rw [← ih lt.le]
    cases e : hit i
    · rw [contrast,contrast,clear h lt e,clear h lt e]
    · exact (marked h lt e a).2.trans (marked h lt e a).1.symm

theorem stops : ending c = opening c := by
  rw [← flat h (le_refl N) false, contrast,at_stop h,at_stop h,both_neg];rfl

theorem head : drift c 0 = false := by
  simp [drift,at_start h]

theorem tail : drift c N = opening c := by
  rw [← stops h,drift,at_stop h,at_stop h,both_neg];rfl

theorem jump {i : ℕ} (hi : i < N) (e : drift c i ≠ drift c (i+1)) : hit i = true := by
  cases yes : hit i
  · exact (e (by rw [drift,drift,clear h hi yes,clear h hi yes])).elim
  · rfl

/-- The oracle bit need not be monotone. With known endpoints at most d
additional rounds of querying the two port colors at a midpoint suffice. -/
theorem pinpoint (d : ℕ) (size : N ≤ 2^d) (on : opening c = true) :
    let j := Bisect.locate (drift c) 0 N d
    j < N ∧ hit j = true := by
  have e : drift c 0 ≠ drift c N := by rw [head h,tail h,on];decide
  have pos : 0 < N := Nat.pos_of_ne_zero (fun z => e (by rw [z]))
  have p := Bisect.finds (drift c) 0 N d pos (by simpa using size) e
  exact ⟨p.2.1,jump h p.2.1 p.2.2⟩

theorem forces : opening c = true ↔ live N hit := by
  constructor
  · intro e
    have p := pinpoint h N (Nat.lt_two_pow_self).le e
    exact ⟨_,p⟩
  · rintro ⟨i,hi,yes⟩
    exact (flat h hi.le false).symm.trans (marked h hi yes false).1

theorem start_pair : c (start false) ≠ c (start true) ↔ live N hit :=
  (xor_iff _ _).symm.trans h.forces

theorem stop_pair : c (stop false) ≠ c (stop true) ↔ live N hit := by
  rw [← xor_iff,← h.forces,← h.stops];rfl
end Correct
end Calibration
