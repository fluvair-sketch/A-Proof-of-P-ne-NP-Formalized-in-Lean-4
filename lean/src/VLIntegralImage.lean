import VLManyCompare

/-!
Only the integer classes among a paid matrix's outputs are spent on
the shared inputs. Regardless of the dyadic height, there are at most
Q^rank such classes. The full output may be much larger.
-/
namespace VerifierLift.Fraction
noncomputable section
open scoped Classical
open LinearMap PNP Replay Residue
variable {I J : Type} [Fintype I] [Fintype J] {q h : ℕ}

def whole (q : ℕ) (A : Matrix J I ℝ) := image q A ⊓ integers J q

theorem integer_count {A : Matrix J I ℝ} (a : Clear h A) (q : ℕ) :
    Nat.card (whole q A) ≤ 2^(q*A.rank) := by
  let M := (range (act A)).comap (emb J)
  let f := (reduce J q).domRestrict M
  let g : M →ₗ[ℤ] range (act A) :=
    ((emb J).comp M.subtype).codRestrict _ (fun z => z.property)
  have gi : Function.Injective g := by
    intro x y e
    exact Subtype.ext (emb_inj (congrArg Subtype.val e))
  have dim : Module.finrank ℤ M ≤ A.rank :=
    (LinearMap.finrank_le_finrank_of_injective gi).trans (height_rank a)
  have van (x : M) : f ((2^q:ℕ) • x)=0 := by
    change reduce J q ((2^q:ℕ) • x.val)=0
    rw [unit0]
    exact ⟨x.val,rfl⟩
  have d := period f (2^q) van
  let _ : Finite (range f) := Nat.finite_of_card_ne_zero
    (ne_zero_of_dvd_ne_zero (by positivity) d)
  have le : whole q A ≤ range f := by
    rintro i ⟨⟨u,eq⟩,⟨v,rfl⟩⟩
    have e : proj J q (act A u-emb J v)=0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr eq
    obtain ⟨z,hz⟩ := mod0.mp e
    let w := (2^q:ℕ) • z + v
    have resp : emb J w=act A u := by unfold w;rw [map_add,map_nsmul,hz,sub_add_cancel]
    have mem : w∈M := show emb J w∈range (act A) from ⟨_,resp.symm⟩
    exact ⟨⟨w,mem⟩,(congrArg (proj J q) resp).trans eq⟩
  rw [← pow_mul] at d
  exact (mono le).trans ((Nat.le_of_dvd (by positivity) d).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ dim)))

variable {V : Type} [AddCommGroup V]

theorem one_side (A B H : Submodule ℤ V) [Finite A] [Finite B] [Finite H]
    (sub : H≤A⊔B) :
    Nat.card ↥(A⊓B) * Nat.card H ≤ Nat.card A * Nat.card ↥(B⊓H) := by
  let _ := finite_sum A B
  let _ := finite_sum B H
  have le := mono (show B⊔H≤A⊔B from sup_le le_sup_right sub)
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α:=↥B))
  calc
    _ = Nat.card ↥(A⊓B) * (Nat.card ↥(B⊓H)*Nat.card ↥(B⊔H)) := by
       rw [sums];ac_rfl
    _ ≤ Nat.card ↥(A⊓B) * (Nat.card ↥(B⊓H)*Nat.card ↥(A⊔B)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
    _ = Nat.card ↥(A⊓B) * Nat.card ↥(A⊔B) * Nat.card ↥(B⊓H) := by ac_rfl
    _ = _ := by rw [sums];ac_rfl

theorem overlap (A B H U : Submodule ℤ V) [Finite A] [Finite B] [Finite H]
    (D : V →ₗ[ℤ] V) (zero : ∀ z, D (D z)=0) (stable : H.map D ≤ H)
    (small : U≤H) (bills : ∀ z∈U, z-D z∈A ∧ D z∈B) :
    Nat.card U * Nat.card (H.map D) ≤ Nat.card ↥(A⊓B) * Nat.card H := by
  let K := H ⊓ ker D
  let X := U ⊓ ker D
  let Y := U.map D
  have sub : X⊔Y≤K := by
    refine sup_le (inf_le_inf_right _ small) ?_
    rintro _ ⟨v,h,rfl⟩
    exact ⟨stable ⟨v,small h,rfl⟩,zero _⟩
  have common : X⊓Y≤A⊓B := by
    rintro _ ⟨⟨p,z⟩,⟨u,h,rfl⟩⟩
    have a := (bills _ p).1
    rw [mem_ker.mp z,sub_zero] at a
    exact ⟨a,(bills _ h).2⟩
  let _ : Finite K := finite_of (show K≤H from inf_le_left)
  let _ : Finite ↥(A⊓B) := finite_of inf_le_left
  have one : Nat.card X * Nat.card Y = Nat.card U := restrict D U
  have two : Nat.card K * Nat.card (H.map D)=Nat.card H := restrict D H
  rw [← one,← sums,← two,← mul_assoc (Nat.card ↥(A⊓B))]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (mono common) (mono sub))

end
end VerifierLift.Fraction
