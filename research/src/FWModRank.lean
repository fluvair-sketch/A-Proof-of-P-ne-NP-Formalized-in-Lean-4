import FWModPick
import FWModSplit
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Integer reduction cannot increase the rank of the real matrix.
Recover an identity of size rank mod 2, lift its two outer factors,
and compare determinants. No restriction on the real factors is needed. -/
namespace FinalWeave.Rank
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem factor (A : Matrix ι ι (ZMod 2)) :
    ∃ (X : Matrix (Fin A.rank) ι (ZMod 2)) (Y : Matrix ι (Fin A.rank) (ZMod 2)),
       X * A * Y = 1 := by
  let f := A.mulVecLin
  let S := LinearMap.range f
  let e : S ≃ₗ[ZMod 2] (Fin A.rank → ZMod 2) :=
    (Module.finBasis (ZMod 2) S).equivFun
  obtain ⟨i,hi⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  obtain ⟨j,hj⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let x := e.toLinearMap.comp i
  let y := j.comp e.symm.toLinearMap
  have eq : (x.comp f).comp y = LinearMap.id := by
    apply LinearMap.ext
    intro u
    have m (z : S) : f (j z) = S.subtype z :=
      congrArg S.subtype (LinearMap.congr_fun hj z)
    change e (i (f (j (e.symm u)))) = u
    rw [m,show i (S.subtype (e.symm u)) = e.symm u from
      LinearMap.congr_fun hi (e.symm u),e.apply_symm_apply]
  refine ⟨LinearMap.toMatrix' x,LinearMap.toMatrix' y,?_⟩
  have main := congrArg LinearMap.toMatrix' eq
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id] at main
  have z : LinearMap.toMatrix' f = A := by
    rw [show f = Matrix.toLin' A from rfl,LinearMap.toMatrix'_toLin']
  rwa [z] at main

def reduce {κ : Type} (A : Matrix ι κ ℤ) := A.map (Int.castRingHom (ZMod 2))
def lift {κ : Type} (A : Matrix ι κ (ZMod 2)) : Matrix ι κ ℤ :=
  Matrix.of fun i j => ((A i j).val : ℤ)

omit [Fintype ι] [DecidableEq ι] in
theorem reduce_lift {κ : Type} (A : Matrix ι κ (ZMod 2)) : reduce (lift A)=A := by
  ext i j
  change (((A i j).val : ℤ) : ZMod 2) = A i j
  simp

theorem rank_mod (Z : Matrix ι ι ℤ) :
    (reduce Z).rank ≤ (Z.map (Int.castRingHom ℝ)).rank := by
  obtain ⟨X,Y,e⟩ := factor (reduce Z)
  let D := lift X * Z * lift Y
  have md : reduce D=1 := by
    have prod {m n l : Type} [Fintype n] (a : Matrix m n ℤ) (b : Matrix n l ℤ) :
        reduce (a*b)=reduce a * reduce b := Matrix.map_mul
    rw [show D=lift X * Z * lift Y from rfl,prod,prod,reduce_lift,reduce_lift]
    exact e
  have nz : D.det ≠ 0 := by
    intro n
    have det : (reduce D).det=0 := by
      change (D.map (fun x => (x : ZMod 2))).det=0
      rw [← Int.cast_det,n,Int.cast_zero]
    rw [md,Matrix.det_one] at det
    exact one_ne_zero det
  have nzR : (D.map (Int.castRingHom ℝ)).det ≠ 0 := by
    change (D.map (fun x => (x : ℝ))).det≠0
    rw [← Int.cast_det]
    exact_mod_cast nz
  have r := Matrix.rank_of_det_ne_zero nzR
  rw [Fintype.card_fin] at r
  refine r.ge.trans ?_
  unfold D
  rw [Matrix.map_mul, Matrix.map_mul]
  exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)

theorem cleared_cap (C : Matrix ι ι ℝ) (b : ℕ) (Z : Matrix ι ι ℤ)
    (hz : ∀ i j, (2:ℝ)^b*C i j=(Z i j:ℝ)) :
    (reduce Z).rank ≤ C.rank := by
  have eq : Z.map (Int.castRingHom ℝ) = (2:ℝ)^b • C := by
    ext i j
    exact (hz i j).symm
  have result := rank_mod Z
  rwa [eq, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
    (by positivity : (2:ℝ)^b≠0))] at result

end
end FinalWeave.Rank
#print axioms FinalWeave.Rank.cleared_cap
