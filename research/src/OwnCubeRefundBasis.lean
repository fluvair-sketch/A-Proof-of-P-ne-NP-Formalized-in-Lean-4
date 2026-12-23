import OwnCubeRefundCycle

/-! Take only paid representatives, once each, and one correction
for each nonrepresentative. These M rows give an explicit invertible
matrix, with inverse given by one addition. No charge is assigned
to changing basis in the lower bound. -/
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
local notation "B" => Switch.table s P z f
local notation "L" => Switch.leader s P z f

def reused (k : ℕ) : Square (3*u) :=
  Matrix.of fun i j => if L k i=i then 0 else B k i j
def stock (k : ℕ) : Square (3*u) := 1-reused s P z f k
def release (k : ℕ) : Square (3*u) := 1+reused s P z f k

theorem actual_rows (k : ℕ) (i j) :
    stock s P z f k i j =
      if i∈Switch.paid s P z f k then B k i j else first s P z f k i j := by
  rw [stock,first,reused,Matrix.sub_apply,Matrix.sub_apply,Matrix.of_apply]
  simp only [correct]
  by_cases eq : L k i=i
  · simp [eq,Switch.table,Matrix.one_apply]
  simp [eq]

theorem square_zero (k : ℕ) : reused s P z f k * reused s P z f k=0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases picked : L k i=a
  · subst a
    have fixed := settles s P z f (le_refl k) i
    simp [reused,fixed]
  simp [reused,Switch.table,picked]

theorem invert (k : ℕ) :
    stock s P z f k*release s P z f k=1 ∧ release s P z f k*stock s P z f k=1 := by
  unfold stock release
  constructor <;> simp [mul_sub,sub_mul,mul_add,add_mul,square_zero]

def move (k l : ℕ) := stock s P z f l * release s P z f k

theorem recharge (k l : ℕ) :
    move s P z f k l * stock s P z f k = stock s P z f l := by
  rw [move,mul_assoc,(invert s P z f k).2,mul_one]

theorem compose (a b c : ℕ) :
    move s P z f b c * move s P z f a b = move s P z f a c := by
  unfold move
  rw [←mul_assoc,mul_assoc _ (release s P z f b) _,(invert s P z f b).2,mul_one]

theorem loop (k l : ℕ) : move s P z f l k * move s P z f k l = 1 :=
  (compose s P z f k l k).trans (invert s P z f k).1

theorem rank (k : ℕ) : (stock s P z f k).rank=2^(3*u) := by
  have lower := Matrix.rank_mul_le_left (stock s P z f k) (release s P z f k)
  rw [(invert s P z f k).1,Matrix.rank_one,Fintype.card_fin] at lower
  exact Nat.le_antisymm (Matrix.rank_le_width _) lower

theorem needs (k b : ℕ) {V : _root_.Matrix (Fin b) (Slot (3*u)) ℝ}
    {W : _root_.Matrix (Slot (3*u)) (Fin b) ℝ} (build : W*V=stock s P z f k) :
    2^(3*u)≤b := by
  have low := Matrix.rank_mul_le_left W V
  rw [build,rank] at low
  exact low.trans (Matrix.rank_le_width _)

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.actual_rows
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.invert
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.recharge
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.loop
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.rank
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.needs
