import OwnCubeRefundCarry

/-! The last half-unit can supply the odd diagonal. If it supplies
the *whole* parity pattern, that half contribution already has
full rank. A zero diagonal also need not mean a saving: the raw
off-diagonal difference here is itself full rank. -/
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

variable {E q : ℕ} {X : Square E}

theorem parity (integer : Dyadic 0 X) (odd : Divisible 1 (1-X)) :
    X.rank=2^E := by
  have eq : X+(1-X)=1 := by abel
  have nonzero : 0 < |(X+(1-X)).det| := by rw [eq,Matrix.det_one];norm_num
  have bound : |(X+(1-X)).det| < 2 := by rw [eq,Matrix.det_one];norm_num
  have high := PNP.Determinant.rank_height X (1-X) integer odd nonzero bound
  rw [Fintype.card_fin,one_mul,Nat.add_zero,one_mul] at high
  exact le_antisymm (Matrix.rank_le_width _) high

theorem half (low : Dyadic 1 X) (odd : Divisible 1 (1-(X+X))) :
    X.rank=2^E ∧ (X+X).rank=2^E := by
  have full := parity (gains_bit (b:=0) low) odd
  have le := Matrix.rank_mul_le_left X (1+1 : Square E)
  rw [mul_add,mul_one,full] at le
  exact ⟨le_antisymm (Matrix.rank_le_width _) le,full⟩

theorem cost_of_level (pos : 1≤q) (step : AtLevel X q) :
    X.rank=2^E := by
  obtain ⟨valid,_,int⟩ := exact_digit step
  exact parity int (reduce_power valid pos)

theorem all_ranks (large : 2≤E) (k : ℕ) : (pulse (off E) k).rank=2^E := by
  cases k with
  | zero =>
    have step := cost_of_level (le_refl 1) (first_carry large)
    rw [pulse] at step
    have le := Matrix.rank_mul_le_left (pulse (off E) 0) (pulse (off E) 0)
    rw [step] at le
    exact le_antisymm (Matrix.rank_le_width _) le
  | succ k =>
    exact cost_of_level (Nat.succ_pos k) (iterate large (Nat.succ_pos k))

theorem unavoidable (large : 2≤E) (k : ℕ) {r : ℕ}
    {U : _root_.Matrix (Slot E) (Fin r) ℝ} {V : _root_.Matrix (Fin r) (Slot E) ℝ}
    (net : U*V=pulse (off E) k) : 2^E≤r := by
  have le := Matrix.rank_mul_le_left U V
  rw [net,all_ranks large] at le
  exact le.trans (Matrix.rank_le_width _)

def halves (X : Square E) := (1/2 : ℝ) • X

theorem combined_half (large : 2≤E) (pos : 1≤q) :
    let X := pulse (off E) q
    let H := halves X
    (H+H=X) ∧ Dyadic 1 H ∧ Divisible q (1-(H+H)) ∧
      ¬Divisible (q+1) (1-(H+H)) ∧ H.rank=2^E ∧ (H+H).rank=2^E := by
  let X := pulse (off E) q
  obtain ⟨valid,high,integer⟩ := carry large pos
  have eq : halves X+halves X=X := by
    rw [halves,←add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have dy : Dyadic 1 (halves X) := by
    intro i j
    obtain ⟨a,h⟩ := integer i j
    refine ⟨a,?_⟩
    change (2:ℝ)^1*((1/2:ℝ)*X i j)=_
    rw [←h]
    change (2:ℝ)^1*((1/2:ℝ)*X i j)=(2:ℝ)^0*X i j
    ring
  have enough : Divisible q (1-(halves X+halves X)) := by rw [eq];exact valid
  exact ⟨eq,dy,enough,fun yes => high (by rw [eq] at yes;exact yes),
    half dy (reduce_power enough pos)⟩

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.parity
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.half
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.all_ranks
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.unavoidable
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.combined_half
