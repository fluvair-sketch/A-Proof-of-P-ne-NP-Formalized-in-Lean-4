import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A nonsingular row selection that attains every rank cap lets each
    source prescribe its own input.  The chosen rows determine every
    other row of that source. -/
namespace FinalWeave.Split

private theorem read_on_span {ι κ : Type} [Fintype ι] {K : Type} [Field K]
    (T : Matrix κ ι K) (x y : ι → K) (agree : T.mulVec x=T.mulVec y)
    (v : ι → K) (hv : v∈Submodule.span K (Set.range T.row)) :
    dotProduct v x=dotProduct v y := by
  induction hv using Submodule.span_induction with
  | mem u h =>
    obtain ⟨j,rfl⟩ := h
    exact congrFun agree j
  | zero => rw [zero_dotProduct,zero_dotProduct]
  | add u v _ _ hu hv => rw [add_dotProduct,add_dotProduct,hu,hv]
  | smul a u _ hu => rw [smul_dotProduct,smul_dotProduct,hu]

private theorem determined {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (C T : Matrix ι ι K) (S : Finset ι) (good : T.det≠0)
    (rows : ∀ r∈S, ∀ j, T r j=C r j) (cap : C.rank≤S.card)
    (x y : ι → K) (agree : ∀ r∈S, T.mulVec x r=T.mulVec y r) :
    C.mulVec x=C.mulVec y := by
  let e : S → ι := fun r => r.val
  let R := T.submatrix e id
  have ind : LinearIndependent K R.row :=
    (Matrix.linearIndependent_rows_of_det_ne_zero good).comp e Subtype.val_injective
  have sub : Set.range R.row ⊆ Set.range C.row := by
    rintro _ ⟨r,rfl⟩
    exact ⟨r.val,funext fun j => (rows r.val r.property j).symm⟩
  have whole : Submodule.span K (Set.range R.row)=Submodule.span K (Set.range C.row) := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono sub)
    rw [← C.rank_eq_finrank_span_row,← R.rank_eq_finrank_span_row,ind.rank_matrix,
      Fintype.card_coe]
    exact cap
  have eq : R.mulVec x=R.mulVec y := funext fun r => agree r.val r.property
  funext i
  apply read_on_span R x y eq (C.row i)
  rw [whole]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem split_read {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (w : α → ℕ) (Z : α → Matrix ι ι (ZMod 2)) (f : ι → Option α)
    (T : Matrix ι ι (ZMod 2)) (good : T.det ≠ 0)
    (full : ∀ i, (Finset.univ.filter (fun r => f r=some i)).card=w i)
    (pick : ∀ r i, f r=some i → ∀ j, T r j=Z i r j)
    (cap : ∀ i, (Z i).rank ≤ w i) (v : α → ι → ZMod 2) :
    ∃ z : ι → ZMod 2, ∀ i, (Z i).mulVec z=(Z i).mulVec (v i) := by
  let target := fun r => (f r).elim (0 : ZMod 2) (fun i => T.mulVec (v i) r)
  have onto := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.linearIndependent_rows_iff_isUnit (A:=T)).mp
      (Matrix.linearIndependent_rows_of_det_ne_zero good))
  obtain ⟨z,hit⟩ := onto target
  refine ⟨z,fun i => determined (Z i) T _ good ?_ ((cap i).trans_eq (full i).symm) z (v i) ?_⟩
  · intro r hr
    exact pick r i (Finset.mem_filter.mp hr).2
  intro r hr
  rw [hit]
  unfold target
  rw [(Finset.mem_filter.mp hr).2]
  rfl

end FinalWeave.Split

#print axioms FinalWeave.Split.split_read
