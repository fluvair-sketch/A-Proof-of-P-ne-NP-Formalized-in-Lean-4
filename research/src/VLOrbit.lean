import VLDefectBill
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
Permutation distance, computed from an ordinary real matrix.  Count
fixed points as one-element cycles.  Parity follows from the actual
sign of the permutation, with no assumption on its cycle structure.
-/
namespace VerifierLift.Orbit
noncomputable section
open scoped Classical
open Equiv Equiv.Perm
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Sq (I : Type) := Matrix I I ℝ
def permM (p : Perm I) : Sq I :=
  Matrix.of fun i j => if p i=j then 1 else 0

@[simp] theorem left (p : Perm I) (D : Sq I) (i j : I) :
    (permM p * D) i j = D (p i) j := by
  simp [permM,Matrix.mul_apply]

@[simp] theorem act (p : Perm I) (z : I → ℝ) (i : I) :
    ((permM p).mulVec z) i = z (p i) := by
  simp [permM, Matrix.mulVec, dotProduct]

@[simp] theorem idM : permM (1 : Perm I) = 1 := by
  ext i j; by_cases e : i=j <;> simp [permM, Matrix.one_apply,e]

abbrev Label (p : Perm I) := Function.fixedPoints p ⊕ ↥(p.cycleFactorsFinset)

def tag (p : Perm I) (i : I) : Label p :=
  if h : p i = i then .inl ⟨i,h⟩
  else .inr ⟨p.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩

theorem onto (p : Perm I) : Function.Surjective (tag p) := by
  rintro (⟨i,h⟩|⟨c,h⟩)
  · exact ⟨i,by rw [tag,dite_eq_left (show p i=i from h)]⟩
  obtain ⟨i,hi⟩ := (mem_cycleFactorsFinset_iff.mp h).1.nonempty_support
  have e := cycle_is_cycleOf hi h
  have ne : p i ≠ i := fun t =>
    mem_support.mp hi (((mem_cycleFactorsFinset_iff.mp h).2 i hi).trans t)
  refine ⟨i,?_⟩
  rw [tag,dite_eq_right ne]
  exact congrArg Sum.inr (Subtype.ext e.symm)

theorem same_tag (p : Perm I) (i j : I) : tag p i=tag p j ↔ p.SameCycle i j := by
  by_cases hi : p i=i
  · constructor
    · intro h
      by_cases hj : p j=j
      · rw [tag,tag,dite_eq_left hi,dite_eq_left hj] at h
        exact (congrArg Subtype.val (Sum.inl.inj h)).sameCycle _
      · rw [tag,tag,dite_eq_left hi,dite_eq_right hj] at h
        contradiction
    exact fun h => congrArg (tag p) (h.eq_of_left hi)
  by_cases hj : p j=j
  · constructor
    · intro h
      rw [tag,tag,dite_eq_right hi,dite_eq_left hj] at h
      contradiction
    exact fun h => congrArg (tag p) (h.eq_of_right hj)
  rw [tag,tag,dite_eq_right hi,dite_eq_right hj,
    sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr hi) (mem_support.mpr hj)]
  exact ⟨fun h => congrArg Subtype.val (Sum.inr.inj h),
    fun h => congrArg Sum.inr (Subtype.ext h)⟩

def spread (p : Perm I) : (Label p → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun z := fun i => z (tag p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem faithful (p : Perm I) : Function.Injective (spread p) := by
  intro f g eq
  funext c
  obtain ⟨i,rfl⟩ := onto p c
  exact congrFun eq i

theorem constant (p : Perm I) (z : I → ℝ) (e : ∀ i, z (p i)=z i)
    {i j : I} (h : p.SameCycle i j) : z i=z j := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,e];exact ih

theorem kernel (p : Perm I) :
    LinearMap.ker (1-permM p).mulVecLin = LinearMap.range (spread p) := by
  ext z
  rw [LinearMap.mem_ker]
  change (1-permM p).mulVec z = 0 ↔ _
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
  constructor
  · intro h
    have e : ∀ i, z (p i)=z i := fun i => (act p z i).symm.trans (congrFun h.symm i)
    choose rep val using onto p
    refine ⟨fun c => z (rep c),?_⟩
    funext i
    exact constant p z e ((same_tag p _ _).mp (val (tag p i)))
  · rintro ⟨v,rfl⟩
    funext i
    rw [act]
    exact congrArg v ((same_tag p i (p i)).mpr SameCycle.rfl.apply_right)

def length (p : Perm I) := (1-permM p).rank

theorem formula (p : Perm I) :
    length p + Fintype.card (Label p) = Fintype.card I := by
  have h := (1-permM p).mulVecLin.finrank_range_add_finrank_ker
  rw [kernel,LinearMap.finrank_range_of_inj (faithful p),Module.finrank_pi,
    Module.finrank_pi] at h
  exact h

theorem moved (p : Perm I) :
    length p + p.cycleType.card = p.cycleType.sum := by
  have h := formula p
  have c : p.cycleType.card = p.cycleFactorsFinset.card := by
    rw [cycleType_def,Multiset.card_map];rfl
  rw [Fintype.card_sum,card_fixedPoints,Fintype.card_coe,← c] at h
  have := sum_cycleType_le p
  omega

theorem orientation (p : Perm I) : sign p = (-1 : ℤˣ) ^ length p := by
  rw [sign_of_cycleType,← moved p,add_assoc,← two_mul,pow_add,pow_mul]
  simp

theorem pair_rank (p r : Perm I) :
    (permM p - permM r).rank = length (r*p⁻¹) := by
  have e : (permM p - permM r).submatrix p.symm (Equiv.refl I) =
      1 - permM (r*p⁻¹) := by
    ext i j
    by_cases e : r (p.symm i)=j <;> simp [permM,Matrix.one_apply,Perm.mul_apply,e]
  rw [← Matrix.rank_submatrix (permM p - permM r) p.symm (Equiv.refl I),e]
  rfl

theorem zero_iff (p : Perm I) : length p=0 ↔ p=1 := by
  rw [length,DefectBill.zero_rank,sub_eq_zero]
  constructor
  · intro h
    ext i
    have e := congrArg (fun M : Sq I => M i i) h
    by_contra ne
    have n : p i ≠ i := ne
    simp [permM,n] at e
  · rintro rfl;exact idM.symm

theorem parity (p r : Perm I) {d : ℕ}
    (h : d + length r = length p + length (r*p⁻¹)) : Even d := by
  have a : (-1 : ℤˣ)^d * sign r = 1 * sign r := by
    rw [orientation r,← pow_add,h,pow_add,← orientation p,← orientation (r*p⁻¹),
      map_mul,map_inv,one_mul,← orientation r,mul_left_comm (sign p) (sign r),
      mul_inv_cancel,mul_one]
  have b : (-1 : ℤˣ)^d = 1 := mul_right_cancel a
  have z := congrArg Units.val b
  have hpow : (-1 : ℤ)^d=1 := by simpa using z
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℤ) ≠ 1)).mp hpow

end
end VerifierLift.Orbit
