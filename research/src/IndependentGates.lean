import PNP.Replay
import Mathlib.Data.ZMod.Basic

/-!
# Independent gate columns

Each test reads its own gate as one and every earlier gate as zero. No
condition is imposed on later gates. Free terms can be any functions in
the common kernel of the tests. The results hold for all gate counts,
including zero and 34.
-/

namespace IndependentGates

variable {X : Type*} [Fintype X] {m : ℕ}
    (g t : Fin m → X → ZMod 2)
    (hu : ∀ i, ∑ x, t i x * g i x = 1)
    (hz : ∀ i j, j < i → ∑ x, t i x * g j x = 0)

include hu hz

/-- The test table is upper triangular with unit diagonal. -/
theorem table_det : (Matrix.of t * (Matrix.of g).transpose).det = 1 := by
  have htri : (Matrix.of t * (Matrix.of g).transpose).IsUpperTriangular := by
    intro i j hij
    exact hz i j hij
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ => hu i

private theorem table_unit : IsUnit (Matrix.of t * (Matrix.of g).transpose).det := by
  rw [table_det g t hu hz]
  exact isUnit_one

/-- No nonzero combination of the actual gates is a free term. -/
theorem independent (c : Fin m → ZMod 2) (free : X → ZMod 2)
    (hf : ∀ i, ∑ x, t i x * free x = 0)
    (h : ∀ x, ∑ j, c j * g j x = free x) : c = 0 := by
  let T := Matrix.of t
  let G := (Matrix.of g).transpose
  have hG : G.mulVec c = free := by
    funext x
    change (∑ j, g j x * c j) = free x
    rw [← h x]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hF : T.mulVec free = 0 := funext fun i => hf i
  have hunit : IsUnit (T * G) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (table_unit g t hu hz)
  apply Matrix.mulVec_injective_of_isUnit hunit
  rw [Matrix.mulVec_zero, ← Matrix.mulVec_mulVec, hG, hF]

section Generators

variable {n : ℕ} (w : Fin n → X → ZMod 2)
    (a : Fin m → Fin n → ZMod 2) (free : Fin m → X → ZMod 2)
    (hf : ∀ i j, ∑ x, t i x * free j x = 0)
    (h : ∀ i x, g i x = free i x + ∑ r, a i r * w r x)

include hf h

/-- After testing, any affine generation gives a factorization of the identity. -/
theorem recover :
    ∃ L : Matrix (Fin m) (Fin n) (ZMod 2),
    ∃ R : Matrix (Fin n) (Fin m) (ZMod 2), L * R = 1 := by
  let T := Matrix.of t
  let G := (Matrix.of g).transpose
  let F := (Matrix.of free).transpose
  let W := (Matrix.of w).transpose
  let A := (Matrix.of a).transpose
  have hG : G = F + W * A := by
    apply Matrix.ext
    intro x j
    change g j x = free j x + ∑ r, w r x * a j r
    rw [h j x]
    exact congrArg (fun z => free j x + z) (Finset.sum_congr rfl fun r _ => mul_comm _ _)
  have hF : T * F = 0 := Matrix.ext fun i j => hf i j
  have hfactor : T * G = (T * W) * A := by
    rw [hG, Matrix.mul_add, hF, zero_add, Matrix.mul_assoc]
  refine ⟨(T * G)⁻¹ * (T * W), A, ?_⟩
  rw [Matrix.mul_assoc, ← hfactor]
  exact Matrix.nonsing_inv_mul _ (table_unit g t hu hz)

/-- Even allowing a different free term per gate, at least `m` generators are needed. -/
theorem lowerBound : m ≤ n := by
  obtain ⟨L, R, hLR⟩ := recover g t hu hz w a free hf h
  have hle := (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_width L)
  rw [hLR, Matrix.rank_one, Fintype.card_fin] at hle
  exact hle

end Generators

/-- Normalize the gate columns, not the tests. Gate `i` retains coefficient one
on its original column and can only use additional columns strictly before `i`. -/
theorem normalize :
    ∃ (h : Fin m → X → ZMod 2) (a : Fin m → Fin m → ZMod 2),
      (∀ i, a i i = 1) ∧ (∀ i j, i < j → a i j = 0) ∧
      (∀ i x, h i x = ∑ j, a i j * g j x) ∧
      (∀ i j, ∑ x, t i x * h j x = if i = j then 1 else 0) := by
  let T := Matrix.of t
  let G := (Matrix.of g).transpose
  let M := T * G
  have htri : M.IsUpperTriangular := by
    intro i j hij
    exact hz i j hij
  have hunit : IsUnit M.det := table_unit g t hu hz
  let _ : Invertible M := Matrix.invertibleOfIsUnitDet M hunit
  have hinv : M⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular htri
  have hid : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  refine ⟨fun j x => (G * M⁻¹) x j, fun i j => M⁻¹ j i, ?_, ?_, ?_, ?_⟩
  · intro i
    have hdiag : M i i = 1 := hu i
    have hsum : (M * M⁻¹) i i = M i i * M⁻¹ i i := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
      intro k _ hki
      rcases lt_or_gt_of_ne hki with hk | hk
      · rw [htri hk, zero_mul]
      · rw [hinv hk, mul_zero]
    rw [hid, Matrix.one_apply_eq, hdiag, one_mul] at hsum
    exact hsum.symm
  · intro i j hij
    exact hinv hij
  · intro i x
    change (∑ j, g j x * M⁻¹ j i) = ∑ j, M⁻¹ j i * g j x
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro i j
    have htest : T * (G * M⁻¹) = 1 := by
      rw [← Matrix.mul_assoc]
      exact hid
    change (T * (G * M⁻¹)) i j = if i = j then 1 else 0
    rw [htest, Matrix.one_apply]

end IndependentGates
