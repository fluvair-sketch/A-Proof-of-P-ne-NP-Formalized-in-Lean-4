import OwnCubeRefundBasis

/-! An explicit common input can feed both bills any number of
times. Each use may have its own signed linear map. Only the
aggregate must clear the declared dyadic denominator. The
definitions never count the number of uses in the shared price. -/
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

variable {E n q : ℕ} {s : Supply}

def material {X : Square E} (b : Bill (E:=E) X) := ∑ i, (b.parts i).matrix

def sumCost (parts : Fin n → Piece E) (q : ℕ) :=
  ∑ i, (q+(parts i).height)*(parts i).width

def rankCost (parts : Fin n → Piece E) (q : ℕ) :=
  ∑ i, (q+(parts i).height)*(parts i).matrix.rank

structure Source (E : ℕ) where
  width : ℕ
  uses : ℕ
  input : _root_.Matrix (Fin width) (Slot E) ℝ
  giveA : Fin uses → _root_.Matrix (Slot E) (Fin width) ℝ
  giveB : Fin uses → _root_.Matrix (Slot E) (Fin width) ℝ

namespace Source
variable (b : Source E)
def sideA : Square E := ∑ i, b.giveA i*b.input
def sideB : Square E := ∑ i, b.giveB i*b.input
def total := b.sideA+b.sideB

theorem collapse :
    ((∑ i, b.giveA i)+(∑ i, b.giveB i))*b.input = b.total := by
  rw [Matrix.add_mul,Matrix.sum_mul,Matrix.sum_mul]
  rfl

theorem priced {h : ℕ}
    (A : ∀ i, Dyadic h (b.giveA i*b.input))
    (B : ∀ i, Dyadic h (b.giveB i*b.input)) : Dyadic h b.total := by
  have l := PNP.Determinant.dyadic_sum _ A
  have r := PNP.Determinant.dyadic_sum _ B
  intro i j
  obtain ⟨a,x⟩ := l i j
  obtain ⟨c,y⟩ := r i j
  exact ⟨a+c,by rw [total,Matrix.add_apply,mul_add,sideA,sideB,x,y,Int.cast_add]⟩

def fold (h : ℕ) (valid : Dyadic h b.total) : Piece E :=
  ⟨b.width,h,((∑ i, b.giveA i)+(∑ i, b.giveB i)),b.input,by rw [b.collapse];exact valid⟩

theorem net (h : ℕ) (valid : Dyadic h b.total) : (b.fold h valid).matrix=b.total := b.collapse
end Source

structure Network (w : PNP.ArithmeticTransfer.Joint s n) where
  count : ℕ
  source : Fin count → Source (3*n)
  height : Fin count → ℕ
  clear : ∀ i, Dyadic (height i) (source i).total
  first : material w.first=∑ i, (source i).sideA
  second : material w.second=∑ i, (source i).sideB

variable {w : PNP.ArithmeticTransfer.Joint s n}

def Network.parts (d : Network w) (i : Fin d.count) :=
  (d.source i).fold (d.height i) (d.clear i)

theorem Network.same (d : Network w) :
    ∑ i, (d.parts i).matrix=material w.first+material w.second := by
  rw [d.first,d.second,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (d.source i).net _ _

theorem rank_le (g : Fin n → Piece E) (q : ℕ) : rankCost g q ≤ sumCost g q :=
  Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Piece.rank_cap _)

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.Source.collapse
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.Source.priced
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.Network.same
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.rank_le
