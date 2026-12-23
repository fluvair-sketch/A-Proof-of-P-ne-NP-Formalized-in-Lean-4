import OwnCubePressFlat

/-! Integral rank-one projections anchored by one row or one column.
Both are paid at exactly the original width, with zero height. -/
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

namespace Charges
open VerifierLift
open Bundle (Record Process)
open Port (Board)
variable {E j l : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board E} (r : Record q A l B)

def bar (a : Slot E) (v : Slot E → ℤ) : Square E :=
  Matrix.of fun i j => if j=a then (v i:ℝ) else 0

theorem bar_ok {a : Slot E} {v : Slot E → ℤ} (on : v a=1) :
    Project (bar a v) ∧ (bar a v).rank=1 := by
  let U : _root_.Matrix (Slot E) (Fin 1) ℝ := Matrix.of fun i _ => (v i:ℝ)
  let V : _root_.Matrix (Fin 1) (Slot E) ℝ := Matrix.of fun _ j => if j=a then 1 else 0
  have eq : bar a v=U*V := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_one];by_cases h : j=a <;> simp [U,V,bar,h]
  have cap : (bar a v).rank≤1 := by
    rw [eq]
    exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)
  have low : (bar a v).rank≠0 := by
    intro off
    have h := congrArg (fun X : Square E => X a a) ((DefectBill.zero_rank _).mp off)
    simp [bar,on] at h
  refine ⟨⟨?_,?_⟩,le_antisymm cap (Nat.one_le_iff_ne_zero.mpr low)⟩
  · intro i j
    exact ⟨if j=a then v i else 0,by by_cases h : j=a <;> simp [bar,h]⟩
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single a]
  · by_cases h : j=a <;> simp [bar,h,on]
  · intro k _ h;simp [bar,h]
  simp

theorem row_ok {a : Slot E} {v : Slot E → ℤ} (on : v a=1) :
    Project (bar a v).transpose ∧ (bar a v).transpose.rank=1 := by
  obtain ⟨⟨int,sq⟩,rk⟩ := bar_ok on
  exact ⟨⟨fun i j => int j i,by rw [←Matrix.transpose_mul,sq]⟩,
    by rw [Matrix.rank_transpose,rk]⟩

theorem third (large : 2≤E) (i j : Slot E) : ∃ k, k≠i ∧ k≠j := by
  have size : 4≤2^E := (by decide : 4≤2^2).trans (Nat.pow_le_pow_right (by decide) large)
  by_contra! miss
  have sub : (Finset.univ : Finset (Slot E))⊆{i,j} := by
    intro k _
    by_cases eq : k=i
    · simp [eq]
    simp [miss k eq]
  have card := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at card
  omega

def Points (p : ℕ → Slot E) :=
  ∀ i, p (r.clock i+1)=i ∧ p (r.clock i+2)≠i

theorem point (large : 2≤E) : ∃ p, Points r p := by
  have make (t : ℕ) :
      ∃ k, (∀ i, r.clock i+1=t → k=i) ∧ (∀ i, r.clock i+2=t → k≠i) := by
    by_cases found : ∃ i, r.clock i+1=t
    · obtain ⟨i,e⟩ := found
      refine ⟨i,fun j e' => r.injective (by omega),?_⟩
      rintro j h rfl
      omega
    by_cases old : ∃ i, r.clock i+2=t
    · obtain ⟨i,e⟩ := old
      obtain ⟨k,ne,_⟩ := third large i i
      refine ⟨k,fun j h => (found ⟨j,h⟩).elim,fun j eq => ?_⟩
      rwa [show j=i from r.injective (by omega)]
    exact ⟨r.last,fun j h => (found ⟨j,h⟩).elim,fun j h => (old ⟨j,h⟩).elim⟩
  choose p ok using make
  exact ⟨p,fun i => ⟨(ok _).1 i rfl,(ok _).2 i rfl⟩⟩
end Charges

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.bar_ok
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.row_ok
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.point
