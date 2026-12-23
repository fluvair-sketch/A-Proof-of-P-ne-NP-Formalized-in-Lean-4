import PNP.Replay
import Mathlib.Data.ZMod.Basic

namespace AuditMatrix

/-- A unit upper triangular test table recovers the identity through the shared generators. -/
theorem recover {X : Type} [Fintype X]
    (g : Fin 8 → X → ZMod 2) (test : Fin 8 → X → ZMod 2)
    (hu : ∀ i, ∑ x, test i x * g i x = 1)
    (hz : ∀ i j, j < i → ∑ x, test i x * g j x = 0)
    {m : ℕ} (w : Fin (m+1) → X → ZMod 2)
    (a : Fin 8 → Fin (m+1) → ZMod 2) (free : Fin 8 → X → ZMod 2)
    (hf : ∀ i j, ∑ x, test i x * free j x = 0)
    (h : ∀ i x, g i x = free i x + ∑ r, a i r * w r x) :
    ∃ L : Matrix (Fin 8) (Fin (m+1)) (ZMod 2),
    ∃ R : Matrix (Fin (m+1)) (Fin 8) (ZMod 2), L * R = 1 := by
  let T : Matrix (Fin 8) X (ZMod 2) := Matrix.of test
  let G : Matrix X (Fin 8) (ZMod 2) := Matrix.of fun x j => g j x
  let F : Matrix X (Fin 8) (ZMod 2) := Matrix.of fun x j => free j x
  let W : Matrix X (Fin (m+1)) (ZMod 2) := Matrix.of fun x r => w r x
  let A : Matrix (Fin (m+1)) (Fin 8) (ZMod 2) := Matrix.of fun r j => a j r
  -- Testing annihilates the free columns, so the table factors through W.
  have hG : G = F + W * A := by
    apply Matrix.ext
    intro x j
    change g j x = free j x + ∑ r, w r x * a j r
    rw [h j x]
    exact congrArg (fun z => free j x + z) (Finset.sum_congr rfl fun r _ => mul_comm _ _)
  have hF : T * F = 0 := Matrix.ext fun i j => hf i j
  have hfactor : T * G = (T * W) * A := by
    rw [hG, Matrix.mul_add, hF, zero_add, Matrix.mul_assoc]
  -- The determinant is the product of the eight unit diagonal entries.
  have htri : Matrix.BlockTriangular (T * G) id := by
    intro i j hij
    exact hz i j hij
  have hdet : (T * G).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ => hu i
  refine ⟨(T * G)⁻¹ * (T * W), A, ?_⟩
  rw [Matrix.mul_assoc, ← hfactor]
  apply Matrix.nonsing_inv_mul
  rw [hdet]
  exact isUnit_one

end AuditMatrix
