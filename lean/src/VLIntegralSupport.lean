import VLIntegralImage

/-!
Two useful refinements of the cardinality bound. The first pair does
not need aggregate accuracy. In the second pair, if the total small
error vanishes, only the cheaper of the two height budgets can improve
the integer output volume.
-/
namespace VerifierLift.Fraction
noncomputable section
open scoped Classical
open LinearMap PNP Replay Residue
variable {V : Type} [AddCommGroup V]

theorem support (A B H U : Submodule ℤ V) [Finite H]
    (D : V →ₗ[ℤ] V) (zero : ∀ z, D (D z)=0) (stable : H.map D≤H)
    (small : U≤H) (bills : ∀ z∈U, z-D z∈A ∧ D z∈B) :
    Nat.card U ≤ Nat.card ↥(A⊓H) ∧
    Nat.card U * Nat.card (H.map D) ≤ Nat.card H * Nat.card ↥(B⊓H) := by
  have st (v : V) (h : v∈H) : D v∈H := stable ⟨v,h,rfl⟩
  let _ : Finite ↥(A⊓H) := finite_of inf_le_right
  let _ : Finite ↥(B⊓H) := finite_of inf_le_right
  constructor
  · let R : V →ₗ[ℤ] V := LinearMap.id+D
    have le : (A⊓H).map R≤H := by
      rintro _ ⟨u,a,rfl⟩;exact H.add_mem a.2 (st _ a.2)
    let _ := finite_of le
    have sub : U≤(A⊓H).map R := by
      intro u a
      refine ⟨u-D u,⟨(bills _ a).1,H.sub_mem (small a) (st _ (small a))⟩,?_⟩
      change u-D u+D (u-D u)=u
      rw [map_sub,zero,sub_zero,sub_add_cancel]
    exact (mono sub).trans (map_count _ _)
  · let _ : Finite ↥(H⊓ker D) := finite_of inf_le_left
    have le : U.map D≤B⊓H := by
      rintro _ ⟨u,a,rfl⟩;exact ⟨(bills _ a).2,st _ (small a)⟩
    have cap := Nat.mul_le_mul
      (mono (show U⊓ker D≤H⊓ker D from inf_le_inf_right _ small)) (mono le)
    rw [restrict D U] at cap
    refine (Nat.mul_le_mul_right _ cap).trans_eq ?_
    rw [mul_right_comm,restrict D H]

variable {I K : Type} [Fintype I] [LinearOrder I] [Fintype K] [DecidableEq K]
  {q u v : ℕ} {D A B : Matrix I I ℝ}

theorem minimum_rank (a : Budget q A u) (b : Budget q B v)
    (d : Clear 0 D) (nil : D*D=0) (dual : Dual D K) :
    Nat.card (clean q D A B) ≤ 2^(q*A.rank) ∧
    Nat.card (clean q D A B)*2^(q*Fintype.card K) ≤ 2^(q*(Fintype.card I+B.rank)) := by
  let _ := finite_integers I q
  have st : (integers I q).map (descend q d) ≤ integers I q := by
    rw [image_eq];exact in_group d
  have g := support (image q A) (image q B) (integers I q) (clean q D A B)
    _ (nilpotent d nil) st (clean_le _ _ _) (on_clean d A B)
  obtain ⟨_,x⟩ := a.1
  obtain ⟨_,y⟩ := b.1
  rw [image_eq,size] at g
  refine ⟨g.1.trans (integer_count x _),?_⟩
  rw [Nat.mul_add,pow_add]
  exact (Nat.mul_le_mul_left _ (volume d dual _)).trans
    (g.2.trans (Nat.mul_le_mul_left _ (integer_count y _)))

theorem mixed (a : Budget q A u) (b : Budget q B v)
    (d : Clear 0 D) (nil : D*D=0) (dual : Dual D K)
    (sub : integers I q ≤ image q A⊔image q B) :
    Nat.card (clean q D A B) * 2^(q*Fintype.card K) ≤ 2^(u+q*B.rank) ∧
    Nat.card (clean q D A B) * 2^(q*Fintype.card K) ≤ 2^(v+q*A.rank) := by
  let _ := finite_integers I q
  let _ := a.2.1
  let _ := b.2.1
  have st : (integers I q).map (descend q d) ≤ integers I q := by
    rw [image_eq];exact in_group d
  have z := overlap (image q A) (image q B) (integers I q) (clean q D A B)
    _ (nilpotent d nil) st (clean_le _ _ _) (on_clean d A B)
  rw [image_eq] at z
  obtain ⟨_,x⟩ := a.1
  obtain ⟨_,y⟩ := b.1
  have cap := (Nat.mul_le_mul_left _ (volume d dual q)).trans z
  rw [pow_add,pow_add]
  refine ⟨cap.trans ((one_side _ _ _ sub).trans (Nat.mul_le_mul a.2.2 (integer_count y _))),?_⟩
  rw [inf_comm] at cap
  rw [sup_comm] at sub
  exact cap.trans ((one_side _ _ _ sub).trans (Nat.mul_le_mul b.2.2 (integer_count x _)))

end
end VerifierLift.Fraction
