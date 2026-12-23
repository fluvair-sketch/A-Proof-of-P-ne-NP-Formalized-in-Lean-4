import LatticeCommon
import Mathlib.LinearAlgebra.Matrix.Block

/-! All vertices of the retained subcube are actual inputs with the same description. The failure matrix is literally identical over the entire subcube, even on its unspecified upper triangle. -/
namespace KnotRoundTrip.Next.OwnerRows
open scoped Classical
noncomputable section

namespace Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
variable {j m k n t i : ℕ} {M : TM j} {u v : Digits m} {x y r : Word}

variable {X : Face m} {C : ℕ → RawCircuit} {R : Word → Word} {r' : ℕ → Word}
def fill (X : Face m) (f : ↥(variableAt X) → Bool) : Digits m := fun i =>
  if h : i∈variableAt X then f ⟨i,h⟩ else X.point i
theorem injective (X : Face m) : Function.Injective (fill X) := by
  intro a b h
  funext i
  have e := congrFun h i.val
  simpa [fill,i.property] using e
theorem legal (X : Face m) (f) : live X (fill X f) := by
  intro i h
  have u : i∉variableAt X := fun v => (Finset.mem_sdiff.mp v).2 h
  simp [fill,u]
def vertices (X : Face m) := Finset.univ.image (fill X)
theorem many (X : Face m) : (vertices X).card=2^(m-X.pins.card) := by
  rw [vertices,Finset.card_image_of_injective _ (injective X),Finset.card_univ,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  unfold variableAt
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
theorem member (h : u∈vertices X) : live X u := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
  exact legal _ _

def matrix (M : TM j) (v : Digits m) (k : ℕ) (C : ℕ → RawCircuit) (r : ℕ → Word) :
    Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i h => if answer M v (r h) (C i)=[true] then 0 else 1
theorem constant (g : stage M X R k C r') (a : live X u) (b : live X v) :
    matrix M u k C r'=matrix M v k C r' := by
  ext i j
  simp only [matrix,Matrix.of_apply,(g j j.isLt).2.2.2.1 u a v b]
theorem det (g : stage M X R k C r') (a : live X u) : (matrix M u k C r').det=1 := by
  have h : (matrix M u k C r').IsUpperTriangular := by
    intro i j e
    exact ite_eq_left ((g i i.isLt).2.2.2.2.2 j e u a)
  rw [Matrix.det_of_isUpperTriangular h]
  exact Finset.prod_eq_one (fun i _ => ite_eq_right ((g i i.isLt).2.2.2.2.1 u a))
theorem distinguish (g : stage M X R k C r') {i j : ℕ} (l : i<j) (q : j<k) :
    C i≠C j ∧ r' i≠r' j := by
  have y := (g j q).2.2.2.2.2 i l _ (own X)
  exact ⟨fun e => (g i (l.trans q)).2.2.2.2.1 _ (own X) (by rw [e];exact y),
    fun e => (g j q).2.2.2.2.1 _ (own X) (by rw [←e];exact y)⟩

theorem volume (M : TM j) (X : Face m) (h : X.pins.card≤2*k) :
    2^(m-2*k)≤((vertices X).image (packet M)).card := by
  rw [Finset.card_image_of_injective _ (same _ _),many]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Cube

end
end KnotRoundTrip.Next.OwnerRows
