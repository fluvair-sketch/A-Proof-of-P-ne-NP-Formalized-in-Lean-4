import OwnCubePressArchive
import VLDefectBill
import VLRetarget

/-! At any point of the release, the open rows are all ones and the
other rows are still pinned. The defect of the two exact payments
has rank one as soon as even a single row opens. This is independent
of the number of open rows and the ordering of their release. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

open VerifierLift
open PNP.Determinant (Dyadic)
variable {E : ℕ} (S : Finset (Slot E))

def mask : Square E := Matrix.of fun i j => if i∈S ∨ i=j then 1 else 0

theorem integer : Dyadic 0 (mask S) := by
  intro i j
  refine ⟨if i∈S ∨ i=j then 1 else 0,?_⟩
  by_cases a : i∈S ∨ i=j <;> simp [mask,a]

theorem sealed : mask (∅ : Finset (Slot E))=1 := by
  ext i j
  simp [mask,Matrix.one_apply]

theorem defect_row (i j : Slot E) :
    (mask S*(1-mask S)) i j =
      if i∈S then ∑ k, ((1 : Square E)-mask S) k j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i∈S
  · rw [ite_eq_left h]
    exact Finset.sum_congr rfl fun a _ => by simp [mask,h]
  have row (k) : mask S i k=(1 : Square E) i k := by simp [mask,h,Matrix.one_apply]
  rw [ite_eq_right h]
  simp_rw [row]
  rw [←Matrix.mul_apply,Matrix.one_mul,Matrix.sub_apply,row,sub_self]

theorem defect_le : (mask S*(1-mask S)).rank≤1 := by
  let U : _root_.Matrix (Slot E) (Fin 1) ℝ := Matrix.of fun i _ => if i∈S then 1 else 0
  let V : _root_.Matrix (Fin 1) (Slot E) ℝ :=
    Matrix.of fun _ j => ∑ k, ((1 : Square E)-mask S) k j
  have fact : mask S*(1-mask S)=U*V := by
    ext i j
    rw [defect_row,Matrix.mul_apply,Fin.sum_univ_one]
    by_cases h : i∈S <;> simp [U,V,h]
  rw [fact]
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)

theorem defect_live (wide : 0<E) (used : S.Nonempty) :
    (mask S*(1-mask S)).rank=1 := by
  obtain ⟨i,hi⟩ := used
  have card : 1<Fintype.card (Slot E) := by
    rw [Fintype.card_fin];exact Nat.one_lt_two_pow wide.ne'
  let _ : Nontrivial (Slot E) := Fintype.one_lt_card_iff_nontrivial.mp card
  obtain ⟨j,ne⟩ := exists_ne i
  have neg : (mask S*(1-mask S)) i j<0 := by
    rw [defect_row,ite_eq_left hi]
    apply Finset.sum_neg'
    · intro k _
      by_cases a : k∈S <;> by_cases eq : k=j <;> simp [mask,a,eq]
    exact ⟨i,Finset.mem_univ _,by simp [mask,hi,Ne.symm ne]⟩
  have nz : (mask S*(1-mask S)).rank≠0 := by
    intro zero
    rw [(DefectBill.zero_rank _).mp zero,Matrix.zero_apply] at neg
    exact lt_irrefl _ neg
  exact le_antisymm (defect_le S) (Nat.one_le_iff_ne_zero.mpr nz)

theorem defect (wide : 0<E) :
    (mask S*(1-mask S)).rank = if S.Nonempty then 1 else 0 := by
  by_cases h : S.Nonempty
  · exact (defect_live S wide h).trans (ite_eq_left h).symm
  rw [ite_eq_right h,Finset.not_nonempty_iff_eq_empty.mp h,sealed,sub_self,
    Matrix.mul_zero,Matrix.rank_zero]

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.defect_le
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.defect_live
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.defect
