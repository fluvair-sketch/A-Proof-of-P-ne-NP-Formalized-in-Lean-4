import PNP.Replay
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Counterexample queries for one gate

Round `i` tests the candidate `a i` and returns a counterexample `x i`.
A round counts as one call returning a counterexample or reporting that none
exists, not as one bit of a decision oracle. No enumeration of `X` is needed.
-/

namespace QueryBound

variable {J X : Type*} [Fintype J] {n : ℕ}
variable (f : J → X → ZMod 2) (g : X → ZMod 2)
    (a : Fin n → J → ZMod 2) (x : Fin n → X)
variable (hprev : ∀ i j : Fin n, j < i → (∑ k, a i k * f k (x j)) = g (x j))
    (hmiss : ∀ i : Fin n, (∑ k, a i k * f k (x i)) ≠ g (x i))

include hprev hmiss

/-- The error matrix is upper triangular with nonzero diagonal. Every
factorization of it must therefore have inner dimension at least `n`. -/
private theorem le_card_of_factorization {K : Type*} [Fintype K]
    (A : Matrix (Fin n) K (ZMod 2)) (B : Matrix K (Fin n) (ZMod 2))
    (hAB : ∀ i j : Fin n, (A * B) i j = (∑ k, a i k * f k (x j)) - g (x j)) :
    n ≤ Fintype.card K := by
  have htri : (A * B).IsUpperTriangular := by
    intro i j hji
    rw [hAB, hprev i j hji, sub_self]
  have hdet : (A * B).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [hAB]
    exact sub_ne_zero.mpr (hmiss i)
  calc
    n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ = (A * B).rank := (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card K := A.rank_le_card_width

/-- Even if the returned equations become inconsistent, there are at most
`card J + 1` counterexamples. The extra coordinate holds the target value. -/
theorem counterexamples_le_card_add_one : n ≤ Fintype.card J + 1 := by
  let A : Matrix (Fin n) (Option J) (ZMod 2) :=
    Matrix.of fun i k => Option.elim k 1 (a i)
  let B : Matrix (Option J) (Fin n) (ZMod 2) :=
    Matrix.of fun k j => Option.elim k (-g (x j)) (fun t => f t (x j))
  rw [← Fintype.card_option]
  apply le_card_of_factorization f g a x hprev hmiss A B
  intro i j
  rw [Matrix.mul_apply, Fintype.sum_option]
  change (1 : ZMod 2) * (-g (x j)) + (∑ k, a i k * f k (x j)) = _
  rw [one_mul, add_comm, sub_eq_add_neg]

/-- If one vector fits every returned row, subtract it from each candidate
instead of adding a coordinate. There are then at most `card J` failures. -/
theorem counterexamples_le_card_of_fit
    (hfit : ∃ b : J → ZMod 2, ∀ j : Fin n, (∑ k, b k * f k (x j)) = g (x j)) :
    n ≤ Fintype.card J := by
  obtain ⟨b, hb⟩ := hfit
  let A : Matrix (Fin n) J (ZMod 2) := Matrix.of fun i k => a i k - b k
  let B : Matrix J (Fin n) (ZMod 2) := Matrix.of fun k j => f k (x j)
  apply le_card_of_factorization f g a x hprev hmiss A B
  intro i j
  simp only [Matrix.mul_apply, A, B, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, hb]

/-- Count one final successful query in addition to the failed rounds. -/
theorem queries_le_card_add_one_of_fit
    (hfit : ∃ b : J → ZMod 2, ∀ j : Fin n, (∑ k, b k * f k (x j)) = g (x j)) :
    n + 1 ≤ Fintype.card J + 1 :=
  Nat.succ_le_succ (counterexamples_le_card_of_fit f g a x hprev hmiss hfit)

end QueryBound
