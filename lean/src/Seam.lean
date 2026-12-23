import PNP.Replay

namespace GateSeam

private abbrev F := ZMod 2

/-- Extend a factorization of the identity by one row and one column. -/
theorem seam {m : ℕ} (A : Matrix (Fin 7) (Fin m) (ZMod 2))
    (B : Matrix (Fin m) (Fin 7) (ZMod 2)) (u v : Fin m → ZMod 2) (e : ZMod 2)
    (hab : A * B = 1) (hs : e + ∑ i, u i * v i = 1) :
    ∃ L : Matrix (Fin 8) (Fin (m + 1)) (ZMod 2),
    ∃ R : Matrix (Fin (m + 1)) (Fin 8) (ZMod 2), L * R = 1 := by
  let U : Matrix (Fin 1) (Fin m) F := Matrix.of fun _ j => u j
  let V : Matrix (Fin m) (Fin 1) F := Matrix.of fun i _ => v i
  let E : Matrix (Fin 1) (Fin 1) F := Matrix.of fun _ _ => e
  have hscalar : E + U * V = 1 := by
    apply Matrix.ext
    intro i j
    rw [Subsingleton.elim j i, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply_eq]
    exact hs

  -- In characteristic two, the upper-right block -(U * B) is U * B.
  let X : Matrix (Fin 1 ⊕ Fin 7) (Fin 1 ⊕ Fin m) F := Matrix.fromBlocks 1 U 0 A
  let Y : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin 7) F := Matrix.fromBlocks E (-(U * B)) V B
  have hXY : X * Y = Matrix.fromBlocks 1 0 (A * V) 1 := by
    simp only [X, Y, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul,
      zero_add, neg_add_cancel, hscalar, hab]

  -- Clear the lower-left block by subtracting multiples of the first row.
  let C : Matrix (Fin 1 ⊕ Fin 7) (Fin 1 ⊕ Fin 7) F := Matrix.fromBlocks 1 0 (-(A * V)) 1
  have hprod : (C * X) * Y = 1 := by
    rw [Matrix.mul_assoc, hXY]
    simp only [C, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, neg_add_cancel, Matrix.fromBlocks_one]

  let rows : Fin 8 ≃ (Fin 1 ⊕ Fin 7) := Fintype.equivOfCardEq (by simp)
  let cols : Fin (m + 1) ≃ (Fin 1 ⊕ Fin m) := Fintype.equivOfCardEq (by simp [Nat.add_comm])
  refine ⟨(C * X).submatrix rows cols, Y.submatrix cols rows, ?_⟩
  rw [Matrix.submatrix_mul_equiv, hprod, Matrix.submatrix_one_equiv]

end GateSeam
