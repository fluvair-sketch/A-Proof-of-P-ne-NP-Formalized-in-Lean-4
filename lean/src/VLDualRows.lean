import VLPrefixFrame
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
A bounded integer right inverse for independent rows. If an equation
on cumulative coordinates is a difference or a single value, collapse
all levels except one to zero. The resulting delta constraints still
hold, and the prefix inverse has entries of magnitude at most one on
the resulting vectors. No determinant bound for arbitrary minors is assumed.
-/
namespace VerifierLift.Orbit
noncomputable section
open scoped Classical
open Equiv
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem rows (A : Sq I) :
    ∃ r : Fin A.rank → I, Function.Surjective (A.submatrix r id).mulVec := by
  obtain ⟨T,a,inj,hspan,lin⟩ := exists_linearIndependent' ℝ A.row
  let _ := Fintype.ofInjective a inj
  have size : Fintype.card T=A.rank := by
    rw [Matrix.rank_eq_finrank_span_row,← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp lin
  let e : Fin A.rank ≃ T := (Fintype.equivFinOfCardEq size).symm
  let M := A.submatrix (a ∘ e) id
  have li : LinearIndependent ℝ M.row := lin.comp e e.injective
  have rank : M.rank=Fintype.card (Fin A.rank) := li.rank_matrix
  have h : LinearMap.range M.mulVecLin=⊤ :=
    Submodule.eq_top_of_finrank_eq (rank.trans (Module.finrank_pi ℝ).symm)
  exact ⟨a ∘ e,LinearMap.range_eq_top.mp h⟩

def Thin (a : ℝ) := a=0 ∨ a=1 ∨ a= -1
def cut (t x : ℝ) : ℝ := (if x=t then 1 else 0) - (if 0=t then 1 else 0)

theorem cut_zero (t : ℝ) : cut t 0=0 := by simp [cut]

theorem cut_sub (t x y : ℝ) : Thin (cut t x-cut t y) := by
  unfold cut Thin
  split_ifs <;> norm_num

def Slender (A : Sq I) :=
  ∃ (r : Fin A.rank → I) (V : Matrix I (Fin A.rank) ℝ),
    (A.submatrix r id)*V=1 ∧ ∀ i j, Thin (V i j)

namespace Prefix
variable (b : Prefix I)

/-- A row reads one difference of cumulative coordinates, with the
option to use the fixed zero value as a terminal. -/
def Edges (A : Sq I) :=
  ∀ i, ∃ u : I, ∃ v : Option I, ∀ z : I → ℝ,
    (A.mulVec z) i = b.J.mulVec z u - (v.elim 0 (b.J.mulVec z))

theorem shift_apply (z : I → ℝ) (i : I) :
    b.jump.mulVec z i = if i ∈ b.live then z (b.c i) else 0 := by
  by_cases h : i ∈ b.live
  · rw [ite_eq_left h,← act b.c z i]
    simp only [Matrix.mulVec,dotProduct,jump,Matrix.of_apply,ite_eq_left h]
  · simp [Matrix.mulVec,dotProduct,jump,h]

theorem delta (z : I → ℝ) (t : ℝ) (i : I) :
    Thin (b.K.mulVec (cut t ∘ z) i) := by
  rw [K,Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply,shift_apply]
  split
  · exact cut_sub t _ _
  · simpa [cut_zero] using cut_sub t (z i) 0

theorem shrink {A : Sq I} (h : b.Edges A) (x : I → ℝ) (j : I)
    (unit : A.mulVec x j=1) :
    ∃ w, (∀ i, Thin (w i)) ∧ A.mulVec w j=1 ∧
      ∀ i, A.mulVec x i=0 → A.mulVec w i=0 := by
  choose u v e using h
  let z := b.J.mulVec x
  let t := z (u j)
  let w := b.K.mulVec (cut t ∘ z)
  have eq : b.J.mulVec w = cut t ∘ z := by
    unfold w
    rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp b.inverse,Matrix.one_mulVec]
  have image (i : I) :
      A.mulVec w i = cut t (z (u i))-cut t ((v i).elim 0 z) := by
    rw [e,eq]
    cases v i <;> simp [cut_zero]
  refine ⟨w,b.delta _ _,?_,fun i zero => ?_⟩
  · rw [e] at unit
    have ne : (v j).elim 0 z ≠ t := by
      change t - (v j).elim 0 z=1 at unit
      intro eq'
      rw [eq',sub_self] at unit
      exact zero_ne_one unit
    rw [image]
    change cut t t - cut t ((v j).elim 0 z)=1
    simp [cut,ne]
  · rw [e] at zero
    rw [image,show z (u i)=(v i).elim 0 z from sub_eq_zero.mp zero,sub_self]

theorem slender {A : Sq I} (h : b.Edges A) : Slender A := by
  obtain ⟨r,onto⟩ := rows A
  have delta' (j : Fin A.rank) :
      ∃ w : I → ℝ, (∀ i, Thin (w i)) ∧ ∀ i, A.mulVec w (r i) = if i=j then 1 else 0 := by
    obtain ⟨x,hx⟩ := onto (fun i => if i=j then 1 else 0)
    have val (i : Fin A.rank) : A.mulVec x (r i) = if i=j then 1 else 0 := congrFun hx i
    obtain ⟨w,thin,on',off⟩ := b.shrink h x (r j) (by rw [val,ite_eq_left rfl])
    refine ⟨w,thin,fun i => ?_⟩
    by_cases e : i=j
    · simpa [e] using on'
    · rw [ite_eq_right e]
      exact off _ (by rw [val,ite_eq_right e])
  choose w thin eq using delta'
  refine ⟨r,Matrix.of fun i j => w j i,?_,fun i j => thin j i⟩
  ext i j
  rw [Matrix.one_apply]
  exact eq j i

theorem both {p : Perm I} (hp : b.Supports p) :
    Slender (b.frame.D p) ∧ Slender (1-b.frame.D p) := by
  have eq : b.frame.D p=(1-permM p)*b.J := by
    rw [Matrix.sub_mul,Matrix.one_mul]
    change b.X-permM p*b.X=b.J-permM p*b.J
    exact (neg_inj.mp (by rw [neg_sub,neg_sub,b.addition hp]))
  have left' : 1-b.frame.D p = (permM p-b.jump)*b.J := by
    have inv : b.J-b.jump*b.J=1 := by
      simpa only [K,Matrix.sub_mul,Matrix.one_mul] using b.inverse
    rw [eq,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]
    rw [← inv];abel
  constructor
  · apply b.slender
    intro i
    refine ⟨i,some (p i),fun z => ?_⟩
    rw [eq,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply,act]
    rfl
  · apply b.slender
    intro i
    refine ⟨p i,if i ∈ b.live then some (b.c i) else none,fun z => ?_⟩
    rw [left',← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Pi.sub_apply,act,shift_apply]
    split <;> rfl

end Prefix
end
end VerifierLift.Orbit
