import KnotShear
import VLKnownSearch

/-! Linking matrix for the *chosen* ordered product of pairwise full
twists. The matrix proof does not identify all links with the same
linking matrix. Geometric realization is given separately. -/
namespace KnotRoundTrip.Link
open VerifierLift VerifierLift.Orbit
open KnotRoundTrip.Shear
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]
def pairing (R : Sq I) : Sq (I ⊕ I) := Matrix.fromBlocks 0 R R.transpose 0

abbrev Ends (R : Sq I) :=
  LinearMap.range R.mulVecLin × LinearMap.range R.transpose.mulVecLin

def merge (R : Sq I) : Ends R →ₗ[ℝ] Wire (I ⊕ I) where
  toFun p := Sum.elim p.1.val p.2.val
  map_add' p q := by funext i;cases i <;> rfl
  map_smul' a p := by funext i;cases i <;> rfl

theorem merge_inj (R : Sq I) : Function.Injective (merge R) := by
  intro x y h
  exact Prod.ext (Subtype.ext (funext fun i => congrFun h (.inl i)))
    (Subtype.ext (funext fun i => congrFun h (.inr i)))

theorem image (R : Sq I) :
    LinearMap.range (pairing R).mulVecLin = LinearMap.range (merge R) := by
  ext t
  constructor
  · rintro ⟨v,rfl⟩
    rw [Matrix.mulVecLin_apply,pairing,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,
      Matrix.zero_mulVec,zero_add,add_zero]
    exact ⟨(⟨_,v ∘ Sum.inr,rfl⟩,⟨_,v ∘ Sum.inl,rfl⟩),rfl⟩
  · rintro ⟨⟨⟨u,a,ha⟩,⟨v,b,hb⟩⟩,rfl⟩
    subst u; subst v
    refine ⟨Sum.elim b a,?_⟩
    rw [Matrix.mulVecLin_apply,pairing,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,
      Matrix.zero_mulVec,zero_add,add_zero]
    rfl

theorem pair_rank (R : Sq I) : (pairing R).rank = 2*R.rank := by
  rw [Matrix.rank,image,LinearMap.finrank_range_of_inj (merge_inj R),Module.finrank_prod]
  change R.rank + R.transpose.rank = _
  rw [Matrix.rank_transpose,two_mul]

variable [DecidableEq I]

/-- A strictly descending output is incompatible with a fixed vector.
The label need not be injective. -/
theorem unit_down {J : Type} [LinearOrder J] (label : I → J) (A : Sq I)
    (down : ∀ i j, A i j ≠ 0 → label j < label i) : IsUnit (1-A).det := by
  have fixed (v : Wire I) (h : A.mulVec v=v) : v=0 := by
    by_contra nz
    let s := Finset.univ.filter fun i => v i ≠ 0
    have pos : s.Nonempty := by
      by_contra none
      apply nz
      funext i
      exact Classical.byContradiction fun ne => none ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
    obtain ⟨i,mem,least⟩ := Finset.exists_min_image s label pos
    apply (Finset.mem_filter.mp mem).2
    rw [← congrFun h i]
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : v j=0
    · exact mul_eq_zero_of_right _ e
    · exact mul_eq_zero_of_left (Classical.byContradiction fun bad =>
        not_lt_of_ge (least j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)) (down i j bad)) _
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y e
  have k : ((1 : Sq I)-A).mulVec (x-y)=0 := by rw [Matrix.mulVec_sub,e,sub_self]
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at k
  exact sub_eq_zero.mp (fixed _ k.symm)

theorem rank_down {J : Type} [LinearOrder J] (label : I → J) (R : Sq I)
    (down : ∀ i j, R i j ≠ 0 → label j < label i) :
    (obstruction R).rank=R.rank := by
  have k : ∀ i j, (R*R) i j ≠ 0 → label j < label i := by
    intro i j ne
    by_contra bad
    apply ne
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro u _
    by_cases e : R i u=0
    · rw [e,zero_mul]
    · have f : R u j=0 := Classical.byContradiction fun n =>
        bad (lt_trans (down u j n) (down i u e))
      rw [f,mul_zero]
  rw [show obstruction R=R*(1-R*R) by
    rw [obstruction,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc]]
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ (unit_down label _ k)

open Known Loop
open Complexity BarrierRoundTrip
open Source (Word)
variable {f : Word → Word} {y : Word}

/-- On the retained, publicly solvable rows, a correct proposal is
strictly earlier. Each nonzero entry is a missing candidate, with sign -1. -/
theorem order (hf : correct f) {i j : SlotX y} (nz : restricted f y i j ≠ 0) :
    decode y j < decode y i ∧ restricted f y i j= -1 := by
  have keep' : keep y i := by
    by_contra no
    exact nz (by simp [restricted,no])
  have el : eligible y (decode y i) := keep'
  have here := (hf y _ el).2
  have lt := (here.2.resolve_left el.1.2).2
  have incl (w : Word) (p : Prow y (f (pair y (decode y i))) w) : H y (decode y i) w :=
    ⟨p.1,Or.inr ⟨el.1.1,lt_of_le_of_lt p.2.2 lt⟩⟩
  have act : inside y i ∧ inside y j := by
    by_contra no
    exact nz (by simp [restricted,keep',errors,square,no])
  have atIJ : restricted f y i j =
      indicator (Prow y (f (pair y (decode y i))) (decode y j)) -
      indicator (H y (decode y i) (decode y j)) := by
    simp only [restricted,Matrix.of_apply,ite_eq_left keep',errors,Matrix.sub_apply,
      square,ite_eq_left act]
  rw [atIJ] at nz ⊢
  by_cases yes : Prow y (f (pair y (decode y i))) (decode y j)
  · exact (nz (by simp [indicator,yes,incl _ yes])).elim
  by_cases h : H y (decode y i) (decode y j)
  · exact ⟨(h.2.resolve_left el.1.2).2,by simp [indicator,h,yes]⟩
  exact (nz (by simp [indicator,h,yes])).elim

theorem equal_rank (hf : correct f) (y : Word) :
    defectRank (restricted f y) = (pairing (restricted f y)).rank ∧
    (pairing (restricted f y)).rank = 2*Known.debt f y := by
  have h := rank_down (decode y) (restricted f y) (fun _ _ ne => (order hf ne).1)
  rw [pair_rank,rank_formula,h]
  exact ⟨rfl,rfl⟩

theorem vanishing (hf : correct f) (y : Word) :
    (YB (restricted f y) ↔ Known.debt f y=0) ∧
    (pairing (restricted f y)=0 ↔ Known.debt f y=0) := by
  rw [criterion,← DefectBill.zero_rank,← DefectBill.zero_rank,
    rank_down (decode y) (restricted f y) (fun _ _ ne => (order hf ne).1),pair_rank]
  unfold Known.debt
  omega

end
end KnotRoundTrip.Link
