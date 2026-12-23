import VLDefectBill

/-!
A rank-Lipschitz bound at a square-zero endpoint. The factor in
front of the perturbation rank is one rather than the generic two.
It is essential to use that the old output space lies in its kernel.
-/
namespace VerifierLift.Cancellation
noncomputable section
open Module LinearMap
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem direction (D X : V →ₗ[ℝ] V) (nil : ∀ x, D (D x)=0) :
    finrank ℝ (range D) ≤ finrank ℝ (range (D-X)) +
      finrank ℝ (range (X.comp (LinearMap.id-X))) := by
  let U := ker (D-X)
  let K := ker D
  let g := D.domRestrict U
  let W := range g
  let A := (ker g).map U.subtype
  have agree (x : V) (h : x ∈ U) : D x=X x :=
    sub_eq_zero.mp (show D x-X x=0 from h)
  have wu : W ≤ K := by
    rintro v ⟨u,rfl⟩
    exact nil u.val
  have au : A ≤ U := Submodule.map_subtype_le _ _
  have ak : A ≤ K := by
    rintro v ⟨u,hu,rfl⟩
    exact hu
  have both : W ⊓ A ≤ range (X.comp (LinearMap.id-X)) := by
    rintro v ⟨⟨u,rfl⟩,hu⟩
    have e : D u.val = X u.val := agree u.val u.property
    have p : X (D u.val)=0 := (agree _ (au hu)).symm.trans (nil u.val)
    refine ⟨u.val,?_⟩
    change X (u.val-X u.val)=D u.val
    rw [map_sub,← e,p,sub_zero]
  have dimA : finrank ℝ A=finrank ℝ (ker g) := Submodule.finrank_map_subtype_eq _ _
  have parts : finrank ℝ W + finrank ℝ A = finrank ℝ U := by
    rw [dimA]
    exact g.finrank_range_add_finrank_ker
  have le := Nat.add_le_add
    (Submodule.finrank_mono (show W ⊔ A ≤ K from sup_le wu ak)) (Submodule.finrank_mono both)
  rw [Submodule.finrank_sup_add_finrank_inf_eq,parts] at le
  have left : finrank ℝ (range D)+finrank ℝ K=finrank ℝ V := D.finrank_range_add_finrank_ker
  have right : finrank ℝ (range (D-X))+finrank ℝ U=finrank ℝ V :=
    (D-X).finrank_range_add_finrank_ker
  omega

variable {I : Type} [Fintype I] [DecidableEq I]

theorem square_zero (D X : Matrix I I ℝ) (nil : D*D=0) :
    D.rank ≤ (D-X).rank + (X*(1-X)).rank := by
  have hn (x : I → ℝ) : D.mulVecLin (D.mulVecLin x)=0 := by
    change (D.mulVecLin.comp D.mulVecLin) x=0
    rw [← Matrix.mulVecLin_mul,nil,Matrix.mulVecLin_zero];rfl
  have sub (A B : Matrix I I ℝ) : (A-B).mulVecLin=A.mulVecLin-B.mulVecLin := by
    apply eq_sub_of_add_eq
    rw [← Matrix.mulVecLin_add,sub_add_cancel]
  rw [Matrix.rank,Matrix.rank,Matrix.rank,Matrix.mulVecLin_mul,sub,sub,Matrix.mulVecLin_one]
  exact direction _ _ hn

theorem sharp_triangle (D X : Matrix I I ℝ) (nil : D*D=0) :
    Fintype.card I + D.rank ≤ (1-X).rank + X.rank + (D-X).rank := by
  rw [DefectBill.overlap]
  have h := square_zero D X nil
  omega

end
end VerifierLift.Cancellation
