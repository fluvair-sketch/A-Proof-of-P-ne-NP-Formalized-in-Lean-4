import OwnCubeRefundExtract
import OwnCubeRefundPulse

/-! Each actual comparison bit is a two-label row table.
Their entrywise product realizes the original kernel on the
same chosen slots. The small price is for the separate inputs
to the product, not for a sum of factorizations of its output. -/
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

variable {E n : ℕ} {p : Bits}
    {T : Finset Bits} {F : Bits → Bits} {z : Bits}
    (s : Supply) (P : Pairs p n) (f : Slot E → Input n) (b : Fin (4*E) → Fin n)

def bit (a : Fin (4*E)) (i : Slot E) := IndexSAT.reply s P (f i) (probe (b a))
def test (a : Fin (4*E)) : Square E :=
  Matrix.of fun i j => if bit s P f b a i=bit s P f b a j then 1 else 0

def multiply : Square E :=
  Matrix.of fun i j => ∏ a, test s P f b a i j

theorem individual (a : Fin (4*E)) :
    ∃ w : Bill (E:=E) (test s P f b a), w.G=0 ∧ w.L=0 ∧
      ∀ q, w.price q≤q*2 := by
  have fits (i j) : test s P f b a i j=
      ((if bit s P f b a i=bit s P f b a j then 1 else 0 : ℤ) : ℝ) := by
    by_cases e : bit s P f b a i=bit s P f b a j <;> simp [test,e]
  obtain ⟨w,g,l,c⟩ := Port.rows_bill (bit s P f b a)
    (fun h j => if h=bit s P f b a j then 1 else 0) fits
  have count : Port.labels (bit s P f b a)≤2 := by
    unfold Port.labels
    exact (Finset.card_le_univ _).trans_eq Fintype.card_bool
  exact ⟨w,g,l,fun q => (c q).trans_le (Nat.mul_le_mul_left _ count)⟩

theorem product (selected : Selected s P F T z f b) : multiply s P f b=1 := by
  ext i j
  rw [multiply,Matrix.of_apply,Matrix.one_apply]
  by_cases eq : i=j
  · subst j;simp [test]
  have ne : ∃ a, bit s P f b a i≠bit s P f b a j := by
    by_contra! same
    exact eq (selected.reads (funext same))
  obtain ⟨a,diff⟩ := ne
  rw [ite_eq_right eq]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [test,diff])

def prepay (g : ∀ i, Bill (E:=E) (test s P f b i)) (q : ℕ) :=
  q+∑ i, (g i).price q

theorem discount (wide : 6≤E) :
    ∃ g : ∀ a, Bill (E:=E) (test s P f b a),
      (∀ i, (g i).G=0 ∧ (g i).L=0) ∧ ∀ q>0,
        prepay s P f b g q≤q*(1+2*(4*E)) ∧ prepay s P f b g q<q*2^E := by
  choose g good using individual s P f b
  refine ⟨g,fun i => ⟨(good i).1,(good i).2.1⟩,fun q pos => ?_⟩
  have cap : (∑ i, (g i).price q)≤∑ _i : Fin (4*E), q*2 :=
    Finset.sum_le_sum fun i _ => (good i).2.2 q
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at cap
  have bill : prepay s P f b g q≤q*(1+2*(4*E)) :=
    (Nat.add_le_add_left cap q).trans_eq (by ring)
  exact ⟨bill,bill.trans_lt (Nat.mul_lt_mul_of_pos_left (Block.cheap wide) pos)⟩

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.individual
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.product
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.discount
