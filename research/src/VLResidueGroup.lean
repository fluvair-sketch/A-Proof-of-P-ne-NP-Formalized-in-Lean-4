import VLSquareZero
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.GroupTheory.IndexNSmul

/-! Pure additive counting. No field-valued dimension is substituted
for a finite abelian group cardinality. In particular elements killed
by an intermediate power of two retain their actual multiplicity. -/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open LinearMap
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

theorem count (f : V →ₗ[ℤ] W) :
    Nat.card (ker f) * Nat.card (range f) = Nat.card V := by
  have h := Submodule.card_eq_card_quotient_mul_card (ker f)
  rw [Nat.card_congr f.quotKerEquivRange.toEquiv] at h
  exact h.symm

theorem mono {A B : Submodule ℤ V} [Finite B] (le : A ≤ B) : Nat.card A ≤ Nat.card B :=
  Nat.card_le_card_of_injective _ (Submodule.inclusion_injective le)

theorem finite_of {A B : Submodule ℤ V} [Finite B] (le : A ≤ B) : Finite A :=
  Finite.of_injective _ (Submodule.inclusion_injective le)

theorem sums (A B : Submodule ℤ V) :
    Nat.card ↥(A ⊓ B) * Nat.card ↥(A ⊔ B)=Nat.card A * Nat.card B := by
  let f : A × B →ₗ[ℤ] V := {
    toFun := fun p => p.1.val+p.2.val
    map_add' := by intro p q;dsimp;abel
    map_smul' := by intro a p;dsimp;simp [smul_add] }
  have ran : range f = A ⊔ B := by
    ext v
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨⟨a,b⟩,rfl⟩;exact ⟨_,a.property,_,b.property,rfl⟩
    · rintro ⟨a,ha,b,hb,rfl⟩;exact ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩
  let e : ↥(A ⊓ B) ≃ ker f := {
    toFun := fun x => ⟨(⟨x.val,x.property.1⟩,⟨-x.val,B.neg_mem x.property.2⟩),add_neg_cancel _⟩
    invFun := fun p =>
      ⟨p.val.1.val,p.val.1.property,by
        have u : p.val.1.val+p.val.2.val=0 := p.property
        rw [eq_neg_of_add_eq_zero_left u]
        exact B.neg_mem p.val.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun p => by
      have u : p.val.1.val+p.val.2.val=0 := p.property
      exact Subtype.ext (Prod.ext rfl (Subtype.ext (neg_eq_of_add_eq_zero_left
        ((add_comm _ _).trans u)))) }
  have z := count f
  rw [ran,← Nat.card_congr e,Nat.card_prod] at z
  exact z

theorem finite_sum (A B : Submodule ℤ V) [Finite A] [Finite B] : Finite ↥(A ⊔ B) := by
  have h : 0<Nat.card ↥(A ⊓ B) * Nat.card ↥(A ⊔ B) := by
    rw [sums]
    exact Nat.mul_pos Nat.card_pos Nat.card_pos
  exact Nat.finite_of_card_ne_zero (right_ne_zero_of_mul h.ne')

theorem subadd (A B : Submodule ℤ V) [Finite A] [Finite B] :
    Nat.card ↥(A ⊔ B) ≤ Nat.card A * Nat.card B := by
  let _ : Finite ↥(A ⊓ B) := finite_of inf_le_left
  rw [← sums]
  exact Nat.le_mul_of_pos_left _ Nat.card_pos

theorem restrict (D : V →ₗ[ℤ] W) (U : Submodule ℤ V) :
    Nat.card ↥(U ⊓ ker D) * Nat.card (U.map D) = Nat.card U := by
  let f := D.domRestrict U
  let e : ↥(U ⊓ ker D) ≃ ker f := {
    toFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
    invFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,← LinearMap.range_domRestrict]
  exact count f

/-- Stable even if the ambient group has infinitely many elements. -/
theorem joint (A B H U : Submodule ℤ V) [Finite A] [Finite B] [Finite H]
    (D : V →ₗ[ℤ] V) (nil : ∀ z, D (D z)=0) (stable : H.map D ≤ H)
    (covers : Nat.card H ≤ Nat.card ↥(A ⊔ B)) (small : U ≤ H)
    (pay : ∀ z ∈ U, z-D z∈A ∧ D z∈B) :
    Nat.card U * Nat.card (H.map D) ≤ Nat.card A * Nat.card B := by
  let K := H ⊓ ker D
  let L := U ⊓ ker D
  let Y := U.map D
  have yk : Y ≤ K := by
    rintro z ⟨x,hx,rfl⟩
    exact ⟨stable (Submodule.mem_map.mpr ⟨x,small hx,rfl⟩),nil x⟩
  have lk : L ≤ K := inf_le_inf_right _ small
  have s : L ⊔ Y ≤ K := sup_le lk yk
  have i : L ⊓ Y ≤ A ⊓ B := by
    rintro z ⟨⟨h,hz⟩,⟨u,hu,rfl⟩⟩
    refine ⟨?_,(pay u hu).2⟩
    have e := (pay _ h).1
    rwa [mem_ker.mp hz,sub_zero] at e
  let _ : Finite K := finite_of (show K ≤ H from inf_le_left)
  let _ : Finite ↥(A ⊓ B) := finite_of inf_le_left
  have c1 : Nat.card L * Nat.card Y = Nat.card U := restrict D U
  have c2 : Nat.card K * Nat.card (H.map D)=Nat.card H := restrict D H
  calc
    _ = (Nat.card L * Nat.card Y) * Nat.card (H.map D) := by rw [c1]
    _ ≤ (Nat.card ↥(A ⊓ B) * Nat.card K) * Nat.card (H.map D) := by
      rw [← sums L Y]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (mono i) (mono s))
    _ = Nat.card ↥(A ⊓ B) * Nat.card H := by rw [mul_assoc,c2]
    _ ≤ Nat.card ↥(A ⊓ B) * Nat.card ↥(A ⊔ B) := Nat.mul_le_mul_left _ covers
    _ = _ := sums _ _

end
end VerifierLift.Residue
