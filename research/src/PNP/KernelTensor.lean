import Weave.Anchored
import PNP.Replay
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
Extract an *integer* diagonal from the actual eight names on one certified
cube.  Both (or all three) factors read the same entry. Tensor repetition
uses independent indices, even when the source table itself is reused.
-/
namespace PNP.KernelTensor
noncomputable section
open Weave.SharedFaces (V all8)
open Weave.Anchored (Rows Accepts report)
open Weave.AffineWall (cube p01)
open PNP.Replay (Slot Square)

abbrev Names (n : ℕ) := Fin n → V

def row (a : Rows) : List V := cube (report a) p01

theorem perm {a : Rows} (ha : Accepts a) : (row a).Perm all8 :=
  ((Weave.Verified.contract_iff (ha.1 Weave.Anchored.base) (report a)).mp ha.2).1

def box (t a : V) : ℕ := if t = a then 1 else 0

def contraction (r : List V) (x y z : V) : ℕ :=
  (r.map fun t => box t x * box t y * box t z).sum

theorem count_formula (r : List V) (x y z : V) :
    contraction r x y z = if x = y ∧ y = z then r.count x else 0 := by
  induction r with
  | nil => simp [contraction]
  | cons t r ih =>
    change box t x * box t y * box t z + contraction r x y z = _
    rw [ih,List.count_cons]
    by_cases a : t = x
    · subst t
      by_cases b : x = y
      · subst y; by_cases c : x = z <;> simp [box,c,Nat.add_comm]
      · simp [box,b]
    · simp [box,a]

theorem integer_diagonal {a : Rows} (ha : Accepts a) (x y z : V) :
    contraction (row a) x y z = if x = y ∧ y = z then 1 else 0 := by
  rw [count_formula, Weave.SharedFaces.count_eq_one (perm ha) x]

theorem two_ports {a : Rows} (ha : Accepts a) (x y : V) :
    contraction (row a) x y y = if x = y then 1 else 0 := by
  simp [integer_diagonal ha]

def packed (a : Rows) {n : ℕ} (x y : Names n) : ℕ :=
  ∏ i, contraction (row a) (x i) (y i) (y i)

theorem packed_eq {a : Rows} (ha : Accepts a) {n : ℕ} (x y : Names n) :
    packed a x y = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y; simp [packed,two_ports ha]
  · have hm : ∃ i, x i ≠ y i := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i,hi⟩ := hm
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [two_ports ha, ite_eq_right hi]

/-- Reindexing the independent names uses no matrix rank assumption. -/
def coordinates (n : ℕ) : Slot (3*n) ≃ Names n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,pow_mul]
    have hv : Fintype.card V = 2 ^ 3 := by simp [V]
    rw [hv])

def matrix (a : Rows) (n : ℕ) : Square (3*n) :=
  Matrix.of fun x y => (packed a (coordinates n x) (coordinates n y) : ℝ)

theorem matrix_eq {a : Rows} (ha : Accepts a) (n : ℕ) : matrix a n = 1 := by
  ext x y
  simp [matrix,packed_eq ha,Matrix.one_apply,(coordinates n).injective.eq_iff]

end
end PNP.KernelTensor
