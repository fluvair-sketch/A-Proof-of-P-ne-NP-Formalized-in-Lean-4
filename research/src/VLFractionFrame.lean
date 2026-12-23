import VLFractionPay

/-!
Two integral coordinates per direction. The four duality identities
are the only structural hypotheses in the interpolation argument.
A small entry bound is needed only for the nonzero joint-error example.
-/
namespace VerifierLift.Fraction
noncomputable section
open scoped Classical
open PNP Replay Residue Matrix
variable {E : ℕ} {R : Type} [DecidableEq R]

abbrev Vec (E : ℕ) := Slot E → ℝ

structure Frame (E : ℕ) (R : Type) [DecidableEq R] where
  w : R → Vec E
  v : R → Vec E
  l : R → Vec E
  h : R → Vec E
  w0 : ∀ i, height 0 (w i)
  v0 : ∀ i, height 0 (v i)
  l0 : ∀ i, height 0 (l i)
  h0 : ∀ i, height 0 (h i)
  lw : ∀ i j, l i ⬝ᵥ w j = if i=j then 1 else 0
  hv : ∀ i j, h i ⬝ᵥ v j = if i=j then 1 else 0
  lv : ∀ i j, l i ⬝ᵥ v j = 0
  hw : ∀ i j, h i ⬝ᵥ w j = 0

theorem outer (x y z : Vec E) :
    vecMulVec x y *ᵥ z=(y ⬝ᵥ z) • x := by
  funext i
  simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem rank_sum (x y : R → Vec E) (S : Finset R) :
    (∑ i∈S, vecMulVec (x i) (y i)).rank ≤ S.card :=
  (Determinant.rank_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ =>
    Matrix.rank_vecMulVec_le (x i) (y i))).trans (by simp))

theorem height_sum {x y : R → Vec E} (a : ∀ i,height 0 (x i)) (b : ∀ i,height 0 (y i))
    (S : Finset R) : Clear 0 (∑ i∈S, vecMulVec (x i) (y i)) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact fun _ _ => ⟨0,by simp⟩
  | insert i S ne ih =>
    rw [Finset.sum_insert ne,← sub_neg_eq_add]
    have c : Clear 0 (vecMulVec (x i) (y i)) := dyad (a _) (b _)
    exact c.minus ih.neg

namespace Frame
variable (F : Frame E R)

def bounded := ∀ (i j : R) (a b : Slot E), |F.w i a * F.h j b| ≤ 1
def part (S : Finset R) := ∑ i∈S, vecMulVec (F.w i) (F.h i)
def remove (S : Finset R) := ∑ i∈S, vecMulVec (F.v i) (F.h i)

theorem integral (S : Finset R) : Clear 0 (F.part S) := height_sum F.w0 F.h0 S
theorem v_integral (S : Finset R) : Clear 0 (F.remove S) := height_sum F.v0 F.h0 S

theorem apply (S : Finset R) (z : Vec E) :
    F.part S *ᵥ z=∑ i∈S, (F.h i ⬝ᵥ z) • F.w i := by
  rw [part,sum_mulVec];simp only [outer]

theorem left_zero (S : Finset R) (i : R) : F.part S *ᵥ F.w i=0 := by
  simp [F.apply,F.hw]

theorem right_zero {S : Finset R} {i : R} (out : i∉S) : F.part S *ᵥ F.v i=0 := by
  rw [F.apply]
  exact Finset.sum_eq_zero fun j m => by
    have ne : j≠i := fun e => out (e ▸ m)
    rw [F.hv,ite_eq_right ne,zero_smul]

theorem v_left_zero (S : Finset R) (i : R) : F.remove S *ᵥ F.w i=0 := by
  simp [remove,sum_mulVec,outer,F.hw]

theorem v_fixed {S : Finset R} {i : R} (mem : i∈S) : F.remove S *ᵥ F.v i=F.v i := by
  rw [remove,sum_mulVec,Finset.sum_eq_single_of_mem i mem]
  · rw [outer,F.hv,ite_eq_left rfl,one_smul]
  · intro j _ ne;rw [outer,F.hv,ite_eq_right ne,zero_smul]

variable [Fintype R]
def total := F.part Finset.univ
def rest (T : Finset R) := F.part (Finset.univ\T)

theorem decompose (T : Finset R) : F.total=F.rest T+F.part T :=
  (Finset.sum_sdiff (Finset.subset_univ T)).symm

theorem rank (T : Finset R) : (F.rest T).rank ≤ Fintype.card R-T.card := by
  have h := rank_sum F.w F.h (Finset.univ\T)
  rwa [Finset.card_sdiff_of_subset (Finset.subset_univ T),Finset.card_univ] at h

theorem nil : F.total*F.total=0 := by
  unfold total
  rw [part,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [mul_vecMulVec]
  have z := F.left_zero Finset.univ j
  unfold part at z
  rw [z]
  ext;simp [vecMulVec_apply]

theorem dual : Dual F.total R := by
  let L : Matrix R (Slot E) ℝ := Matrix.of F.l
  let V : Matrix (Slot E) R ℝ := Matrix.of fun i j => F.v j i
  have a : Clear 0 L := fun i => F.l0 i
  have b : Clear 0 V := fun i j => F.v0 j i
  refine ⟨L,V,a,b,?_⟩
  ext i j
  have z : F.total *ᵥ F.v j=F.w j := by
    rw [total,F.apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [F.hv,ite_eq_left rfl,one_smul]
    · intro k _ ne;rw [F.hv,ite_eq_right ne,zero_smul]
  rw [Matrix.mul_apply,Matrix.one_apply]
  change F.l i ⬝ᵥ (F.total *ᵥ F.v j)=_
  rw [z,F.lw]

theorem exact_rank : F.total.rank=Fintype.card R := by
  obtain ⟨L,V,_,_,e⟩ := F.dual
  have lo := (Matrix.rank_mul_le_right L (F.total*V)).trans (Matrix.rank_mul_le_left _ _)
  rw [e,Matrix.rank_one] at lo
  exact le_antisymm ((rank_sum F.w F.h Finset.univ).trans_eq Finset.card_univ) lo

include F in
theorem room : Fintype.card R+Fintype.card R≤2^E := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero F.nil
  rwa [F.exact_rank,Fintype.card_fin] at h

end Frame
end
end VerifierLift.Fraction
