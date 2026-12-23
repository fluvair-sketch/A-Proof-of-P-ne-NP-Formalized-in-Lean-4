import OwnCubeRefundResult

/-! A different start, using only the all-ones table and the
observed bit tests. Each entrywise product both starts the next
step and is used in the two recovery equations. The retained
differences are exact integer tables. -/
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

namespace WeaveBack
variable {p : Bits} {n E : ℕ}
    (s : Supply) (P : Pairs p n) (f : Slot E → Input n) (b : Fin (4*E) → Fin n)

def pointwise (A B : Square E) : Square E := Matrix.of fun i j => A i j*B i j

theorem two_inputs (A B : Square E) :
    pointwise A B + pointwise A (allOn E-B)=A ∧
    pointwise A B + pointwise (allOn E-A) B=B := by
  constructor <;> ext i j <;>
    simp only [pointwise,allOn,Matrix.add_apply,Matrix.of_apply,Matrix.sub_apply] <;> ring

def sample (k : ℕ) (i : Slot E) :=
  if h : k<4*E then bit s P f b ⟨k,h⟩ i else false
def stage (k : ℕ) : Square E :=
  Matrix.of fun i j => if sample s P f b k i=sample s P f b k j then 1 else 0

def state (k : ℕ) : Square E :=
  Matrix.of fun i j => ∏ a ∈ Finset.range k, stage s P f b a i j
def lost (k : ℕ) := pointwise (state s P f b k) (allOn E-stage s P f b k)
def rest (k : ℕ) := pointwise (allOn E-state s P f b k) (stage s P f b k)

theorem start : state s P f b 0=allOn E := by
  ext i j
  simp [state,allOn]

theorem read (a : Fin (4*E)) : stage s P f b a.val=test s P f b a := by
  ext i j
  simp [stage,test,sample,a.isLt]

theorem last : state s P f b (4*E)=multiply s P f b := by
  ext i j
  rw [state,multiply,Matrix.of_apply,Matrix.of_apply,
    ←Fin.prod_univ_eq_prod_range (fun a => stage s P f b a i j)]
  exact Finset.prod_congr rfl fun a _ => by rw [read]

theorem next (k : ℕ) :
    state s P f b (k+1)=pointwise (state s P f b k) (stage s P f b k) := by
  ext i j
  simp only [state,pointwise,Matrix.of_apply,Finset.prod_range_succ]

theorem renew (k : ℕ) :
    state s P f b (k+1)+lost s P f b k=state s P f b k ∧
    state s P f b (k+1)+rest s P f b k=stage s P f b k := by
  rw [next]
  exact two_inputs _ _

def spent (k : ℕ) : Square E := ∑ j ∈ Finset.range k, lost s P f b j

theorem balance (k : ℕ) : state s P f b k+spent s P f b k=allOn E := by
  induction k with
  | zero => simp [start,spent]
  | succ k ih =>
    rw [spent,Finset.sum_range_succ,add_comm _ (lost s P f b k),←add_assoc,
      (renew s P f b k).1]
    exact ih

theorem total {z : Bits} {F : Bits → Bits} {T : Finset Bits}
    (sel : Selected s P F T z f b) :
    state s P f b (4*E)=1 ∧ spent s P f b (4*E) = off E := by
  have one := (last s P f b).trans (product s P f b sel)
  have eq := balance s P f b (4*E)
  rw [one,add_comm] at eq
  exact ⟨one,eq_sub_iff_add_eq.mpr eq⟩

theorem recover_all (k : Fin (4*E)) :
    state s P f b (4*E)+(spent s P f b (4*E)-spent s P f b (k.val+1)) +
      rest s P f b k.val=test s P f b k := by
  calc
    _ = allOn E-spent s P f b (k.val+1)+rest s P f b k.val := by
      rw [←add_sub_assoc,(balance s P f b (4*E))]
    _ = _ := by
      rw [←balance s P f b (k.val+1),add_sub_cancel_right,(renew s P f b k.val).2,read]

theorem same_loss {z : Bits} {F : Bits → Bits} {T : Finset Bits}
    (sel : Selected s P F T z f b) (sat : z∈Complexity.SAT.language) :
    spent s P f b (4*E)=changeAtEnd s P z f ∧
    state s P f b (4*E)=answers s P z f (n+n+1) := by
  obtain ⟨one,offDiag⟩ := total s P f b sel
  exact ⟨offDiag.trans ((raw s P z f sel.matching.distinct).trans (ite_eq_left sat)).symm,
    one.trans (final s P z f sel.matching.distinct).symm⟩
end WeaveBack

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.renew
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.balance
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.recover_all
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.same_loss
