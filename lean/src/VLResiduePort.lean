import VLResidueCost
import VLBoxLift

/-! Preserve the integer test through the nilpotent block and the
permutation from tensor ports to the original power-of-two coordinates. -/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open PNP Replay
open VerifierLift.Orbit (Sq Thin)
variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] {E H : ℕ}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem integral {A : Matrix I J ℝ} (h : ∀ i j, ∃ z : ℤ, A i j=(z:ℝ)) : Clear 0 A := by
  intro i j;rw [pow_zero,one_mul];exact h i j

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem mul_clear {A : Matrix I J ℝ} {B : Matrix J K ℝ}
    (a : Clear 0 A) (b : Clear 0 B) : Clear 0 (A*B) := by
  apply integral
  intro i j
  choose z hz using fun k => a i k
  choose w hw using fun k => b k j
  simp only [pow_zero,one_mul] at hz hw
  exact ⟨∑ k, z k*w k,by simp only [Int.cast_sum,Int.cast_mul,Matrix.mul_apply,hz,hw]⟩

def rows (f : J → I) : Matrix J I ℝ :=
  Matrix.of fun i j => if f i=j then 1 else 0

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem rows_clear (f : J → I) : Clear 0 (rows f) := by
  intro i j;rw [pow_zero,one_mul,rows,Matrix.of_apply];split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

theorem promote {M : Sq I} {u v : J → I} {R : Sq J}
    (sub : M.submatrix u v=R) (h : Lattice.Dual R K H) : Dual M K := by
  obtain ⟨r,W,eq,cap⟩ := h
  have a : Clear 0 (rows (u ∘ r)) := rows_clear _
  have b : Clear 0 (rows v).transpose := fun i j => rows_clear _ j i
  have c : Clear 0 W := integral (fun i j => (cap i j).1)
  refine ⟨rows (u ∘ r),(rows v).transpose*W,a,mul_clear b c,?_⟩
  have proj : rows (u ∘ r)*M*(rows v).transpose=R.submatrix r id := by
    rw [← sub]
    ext i j
    simp [rows,Matrix.mul_apply]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,proj,eq]

omit [DecidableEq I] in
theorem nil_cap (R : Sq I) : (Pencil.twist D R).rank=R.rank := by
  have u := (single (I:=Port D I) (W:=Pencil.Tri) Pencil.c).cap
    (Pencil.extra_width (D:=D) R)
  change (Pencil.twist D R).rank≤1*R.rank at u
  rw [one_mul] at u
  let f := fun i : I => (Sum.inr (i,false) : Port D I)
  have low := Matrix.rank_submatrix_le (Pencil.twist D R) f f
  have sub : (Pencil.twist D R).submatrix f f=R := by ext i j;rfl
  rw [sub] at low
  exact le_antisymm u low

def pack (e : Slot E ≃ Port D I) (R : Sq I) : Square E :=
  (Pencil.twist D R).submatrix e e

omit [DecidableEq I] in
theorem square (e : Slot E ≃ Port D I) (R : Sq I) :
    pack e R * pack e R=0 ∧ (pack e R).rank=R.rank := by
  constructor
  · ext i j
    have h : (Pencil.twist D R*Pencil.twist D R) (e i) (e j)=0 := by
      rw [Pencil.square_zero,Matrix.zero_apply]
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply,Matrix.zero_apply]
    exact (Equiv.sum_comp e (fun k => Pencil.twist D R (e i) k * Pencil.twist D R k (e j))).trans h
  · rw [pack,Matrix.rank_submatrix,nil_cap]

omit [DecidableEq I] [Fintype I] [Fintype D] in
theorem clear_pack {R : Sq I} (e : Slot E ≃ Port D I)
    (h : ∀ i j, Thin (R i j)) : Clear 0 (pack e R) :=
  integral (fun i j => (Lattice.coeff_of_thin (Pencil.thin_twist h (e i) (e j))).1)

omit [Fintype D] in
theorem extract_pack {R : Sq I} (e : Slot E ≃ Port D I) (h : Lattice.Dual R K H) :
    Dual (pack e R) K := by
  let f : I → Slot E := fun i => e.symm (.inr (i,false))
  have eq : (pack e R).submatrix f f=R := by
    ext i j
    simp [pack,f,Pencil.twist]
  exact promote eq h

omit [DecidableEq I] [Fintype I] [Fintype D] in
theorem pack_sub (e : Slot E ≃ Port D I) (A B : Sq I) :
    pack e A-pack e B=pack e (A-B) := by
  have g : Pencil.twist D A-Pencil.twist D B=Pencil.twist D (A-B) := by
    ext (i|⟨i,s⟩) (j|⟨j,t⟩)
    · simp [Pencil.twist]
    · simp [Pencil.twist]
    · simp [Pencil.twist]
    · cases t <;> simp [Pencil.twist] <;> ring
  ext i j
  exact congrArg (fun M : Sq (Port D I) => M (e i) (e j)) g

end
end VerifierLift.Residue
