import PNP.Replay
import Mathlib.Data.ZMod.Basic

namespace GateLift

open PNP.Replay

/-- Lift the selected channels using the representatives 0 and 1. -/
private noncomputable def block {m w : ℕ}
    (L : Matrix (Fin 8) (Fin (m + 1)) (ZMod 2))
    (R : Matrix (Fin (m + 1)) (Fin 8) (ZMod 2))
    (σ : Fin w → Fin (m + 1)) : Piece 3 where
  width := w
  height := 0
  left := Matrix.of fun i k => ((L i (σ k)).val : ℝ)
  right := Matrix.of fun k j => ((R (σ k) j).val : ℝ)
  clears := by
    intro i j
    refine ⟨∑ k : Fin w, ((L i (σ k)).val : ℤ) * ((R (σ k) j).val : ℤ), ?_⟩
    simp only [pow_zero, one_mul, Matrix.mul_apply, Matrix.of_apply,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast]

/-- Isolate channel zero and lift the remaining channels as a single block.
The real residual is entrywise an even integer. -/
theorem lift {m : ℕ}
    (L : Matrix (Fin 8) (Fin (m + 1)) (ZMod 2))
    (R : Matrix (Fin (m + 1)) (Fin 8) (ZMod 2)) (h : L * R = 1) :
    ∃ (A B : PNP.Replay.Piece 3), A.height = 0 ∧ B.height = 0 ∧
      A.width = 1 ∧ B.width = m ∧
      PNP.Determinant.Divisible 1 (1 - (A.matrix + B.matrix)) := by
  let A := block L R (fun _ : Fin 1 => 0)
  let B := block L R (fun k : Fin m => k.succ)
  refine ⟨A, B, rfl, rfl, rfl, rfl, fun (i j : Slot 3) => ?_⟩
  let e : ℤ := if i = j then 1 else 0
  let t : Fin (m + 1) → ℤ := fun k => ((L i k).val : ℤ) * ((R k j).val : ℤ)
  have hzero : ((e - ∑ k, t k : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    calc
      (e : ZMod 2) = (1 : Matrix (Fin 8) (Fin 8) (ZMod 2)) i j := by
        simp only [e, Matrix.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]
      _ = ((∑ k, t k : ℤ) : ZMod 2) := by
        rw [← h, Matrix.mul_apply]
        simp only [t, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzero
  refine ⟨z, ?_⟩
  calc
    _ = ((e - ∑ k, t k : ℤ) : ℝ) := by
      rw [Fin.sum_univ_succ t]
      change (1 : Square 3) i j -
        ((∑ _k : Fin 1, ((L i 0).val : ℝ) * ((R 0 j).val : ℝ)) +
         (∑ k : Fin m, ((L i k.succ).val : ℝ) * ((R k.succ j).val : ℝ))) = _
      simp only [Matrix.one_apply, Fin.sum_univ_one, e, t, Int.cast_sub,
        Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_add, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast]
    _ = (2 : ℝ) ^ 1 * (z : ℝ) := by rw [hz]; simp

end GateLift
