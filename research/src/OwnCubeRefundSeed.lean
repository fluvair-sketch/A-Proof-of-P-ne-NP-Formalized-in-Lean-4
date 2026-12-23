import OwnCubeRefundReal

/-! The startup row is reusable and can be returned untouched.
Post-start spending alone is strictly smaller. The original
joint account also charges for startup. Repeating a common
input and using independent inputs give different ranks. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

variable {p : Bits} {n u : ℕ} (s : Supply) (P : Pairs p n)
    (z : Bits) (f : Slot (3*u) → Input n)

def root (E : ℕ) : Slot E := ⟨0,Nat.two_pow_pos E⟩
local notation "B" => Switch.table s P z f

theorem common (i j : Slot (3*u)) :
    B 0 i j = if root (3*u)=j then 1 else 0 := by
  have chosen : Switch.leader s P z f 0 i=root (3*u) := by
    rw [Switch.equal,show Switch.level n z 0=0 by unfold Switch.level;split <;> rfl]
    have ready : root (3*u)∈possible s P f 0 i := by simp [possible,old]
    exact le_antisymm (least _ _ _ _ ready) (show root _≤_ from Nat.zero_le _)
  simp only [Switch.table,Matrix.of_apply,chosen]

theorem reuse :
    first s P z f 0+B 0=1 ∧ B 0*(first s P z f 0+B 0)=B 0 ∧
      first s P z f 0*(first s P z f 0+B 0)=first s P z f 0 := by
  simp [first]

theorem startup :
    ∃ w : PNP.ArithmeticTransfer.Joint s u, Exact s P z f 0 w ∧
      ∀ q>0, w.first.price q=q*(2^(3*u)-1) ∧ w.second.price q=q ∧
        w.first.price q<q*2^(3*u) ∧ w.first.price q+q=w.charge q := by
  obtain ⟨w,e⟩ := paid_once s P z f 0
  have paid : (Switch.paid s P z f 0).card=1 := by
    rw [Switch.paid_eq,show Switch.level n z 0=0 by unfold Switch.level;split <;> rfl]
    exact initial_count _ _ _
  have cols : (Switch.fixup s P z f 0).card=2^(3*u)-1 := by
    rw [Switch.fixup,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin,paid]
  refine ⟨w,e,fun q pos => ?_⟩
  have right : w.second.price q=q := by rw [e.priceB,paid,Nat.mul_one]
  have eq : w.first.price q+q=w.charge q := by
    change _=w.first.price q+w.second.price q
    rw [right]
  exact ⟨by rw [e.priceA,cols],right,
    (Nat.lt_add_of_pos_right pos).trans_eq (eq.trans (e.cost q)),eq⟩

theorem repeated (k q : ℕ) :
    q+k*(q*(2^(3*u)-1))+(k-1)*q=k*(q*2^(3*u))+(1-min k 1)*q := by
  have pos : 0<2^(3*u) := Nat.two_pow_pos _
  cases k with
  | zero => simp
  | succ k =>
    have e : q*(2^(3*u)-1)+q=q*2^(3*u) := by
      exact (Nat.mul_succ q (2^(3*u)-1)).symm.trans (congrArg (q*·) (Nat.sub_add_cancel pos))
    rw [show min (k+1) 1=1 from min_eq_right (by omega)]
    simp only [Nat.add_sub_cancel,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
    rw [←e]
    ring

def shared_rows (k : ℕ) : _root_.Matrix (Fin k × Slot (3*u)) (Slot (3*u)) ℝ :=
  Matrix.of fun i j => B 0 i.2 j

def independent_rows (k : ℕ) :
    _root_.Matrix (Fin k × Slot (3*u)) (Fin k × Slot (3*u)) ℝ :=
  Matrix.of fun i j => if i.1=j.1 then B 0 i.2 j.2 else 0

theorem independent_rank (k : ℕ) : (independent_rows s P z f k).rank=k := by
  let E := 3*u
  let pick (i : Fin k) := (i,root E)
  have diag : (independent_rows s P z f k).submatrix pick pick=1 := by
    ext i j
    simp [independent_rows,Matrix.one_apply,pick,E,common]
  have low := Matrix.rank_submatrix_le (independent_rows s P z f k) pick pick
  rw [diag,Matrix.rank_one,Fintype.card_fin] at low
  let U : _root_.Matrix (Fin k × Slot (3*u)) (Fin k) ℝ :=
    Matrix.of fun i a => if i.1=a then 1 else 0
  let V : _root_.Matrix (Fin k) (Fin k × Slot (3*u)) ℝ :=
    Matrix.of fun a j => if a=j.1 then B 0 (root E) j.2 else 0
  have fit : U*V=independent_rows s P z f k := by
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single i.1]
    · simp [U,V,independent_rows,common]
    · intro a _ ne
      simp [U,Ne.symm ne]
    simp
  refine le_antisymm ?_ low
  rw [←fit]
  exact (Matrix.rank_mul_le_left U V).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin k))

theorem shared_rank (k : ℕ) (positive : 0<k) : (shared_rows s P z f k).rank=1 := by
  let U : _root_.Matrix (Fin k × Slot (3*u)) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  let V : _root_.Matrix (Fin 1) (Slot (3*u)) ℝ := Matrix.of fun _ j => B 0 (root _) j
  have fit : U*V=shared_rows s P z f k := by
    ext i j
    simp [U,V,Matrix.mul_apply,shared_rows,common]
  let r : Fin 1 → Fin k × Slot (3*u) := fun _ => (⟨0,positive⟩,root _)
  let c : Fin 1 → Slot (3*u) := fun _ => root _
  have diag : (shared_rows s P z f k).submatrix r c=1 := by
    ext i j
    simp [shared_rows,c,common,Matrix.one_apply,Subsingleton.elim i j]
  have low := Matrix.rank_submatrix_le (shared_rows s P z f k) r c
  rw [diag,Matrix.rank_one,Fintype.card_fin] at low
  refine le_antisymm ?_ low
  rw [←fit]
  exact (Matrix.rank_mul_le_left U V).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin 1))

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.reuse
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.startup
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.repeated
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.independent_rank
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.shared_rank
