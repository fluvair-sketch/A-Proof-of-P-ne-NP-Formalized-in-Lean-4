import OwnCubeRefundOdd

/-! Use the actual signed continuation history at its last bit.
Its two original targets are 0 and I. Post the entire restored
matrix in the second bill and I minus that matrix as the actual
large error. No approximation error is used. -/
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

variable {p : Bits} {n u q E : ℕ}
    (s : Supply) (P : Pairs p n) (z : Bits) (f : Slot (3*u) → Input n)

theorem final_run (inj : Function.Injective f) :
    let r := Switch.run s P z f (n+n+1)
    r.Zhat-r.F=1 := by
  dsimp only
  obtain ⟨l,h⟩ := Switch.actual_run s P z f (n+n+1)
  rw [h,l,IndexSAT.shared,←Switch.read,Switch.final s P z f inj,PNP.KernelTensor.matrix_eq s.legal]

def full_width (X : Square E) (int : Dyadic 0 X) : Piece E :=
  ⟨2^E,0,1,X,by rw [one_mul];exact int⟩

theorem identity_bill (X : Square (3*u)) (int : Dyadic 0 X)
    (r : Run (3*u)) (right : r.Zhat-r.F=1) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u, w.run=r ∧ material w.first=0 ∧
      material w.second=X ∧ w.first.G+w.second.G=1-X ∧
      w.first.L=0 ∧ w.second.L=0 ∧
      (∀ k, w.precise k ↔ Divisible k (1-X)) ∧
      ∀ k, w.first.price k=0 ∧ w.second.price k=k*2^(3*u) ∧ w.charge k=k*2^(3*u) := by
  let a : Bill (E:=3*u) (PNP.KernelTensor.matrix s.middle u+r.F-r.Zhat) :=
    ⟨0,fun i => i.elim0,0,0,by
      simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      rw [PNP.KernelTensor.matrix_eq s.legal,←right];abel⟩
  let b : Bill (E:=3*u) (r.Zhat-r.F) :=
    ⟨1,fun _ => full_width X int,1-X,0,by
      rw [right,Fin.sum_univ_one,Piece.matrix,full_width]
      dsimp only
      rw [one_mul,add_zero];abel⟩
  have empty : material a=0 := by simp [material,a]
  have paid : material b=X := by
    change (∑ _ : Fin 1, (full_width X int).matrix)=_
    rw [Fin.sum_univ_one,Piece.matrix,full_width];simp
  have adjust : a.G+b.G=1-X := zero_add _
  refine ⟨⟨r,a,b⟩,rfl,empty,paid,adjust,rfl,rfl,fun k => ?_,fun k => ?_⟩
  · change (Divisible k (a.G+b.G) ∧
      ∀ i j, |((0 : Square (3*u))+0) i j| ≤ 1 / (2:ℝ)^k) ↔ _
    rw [adjust,and_iff_left _]
    intro i j
    simp only [zero_add,Matrix.zero_apply,abs_zero]
    positivity
  have zero : a.price k=0 := by simp [a,Bill.price]
  have size : b.price k=k*2^(3*u) := by
    change (∑ _ : Fin 1, (k+0)*2^(3*u))=_
    rw [Fin.sum_univ_one,Nat.add_zero]
  exact ⟨zero,size,by change a.price k+b.price k=_;rw [zero,size,zero_add]⟩

theorem invoice (inj : Function.Injective f) (sat : z∈Complexity.SAT.language)
    (large : 0<u) (pos : 1≤q) :
    let X := pulse (changeAtEnd s P z f) q
    ∃ w : PNP.ArithmeticTransfer.Joint s u, w.run=Switch.run s P z f (n+n+1) ∧
      material w.first=0 ∧ material w.second=X ∧
      w.first.G+w.second.G=1-X ∧ w.first.L=0 ∧ w.second.L=0 ∧
      w.precise q ∧ ¬w.precise (q+1) ∧
      w.charge q=q*2^(3*u) ∧ X.rank=2^(3*u) ∧
      (halves X).rank=2^(3*u) := by
  let X := pulse (changeAtEnd s P z f) q
  have wide : 2≤3*u := by omega
  obtain ⟨stage,valid,late,int⟩ := on_actual s P z f inj sat wide pos
  obtain ⟨w,run,a,b,g,l,r,accuracy,price⟩ := identity_bill s X int _ (final_run s P z f inj)
  refine ⟨w,run,a,b,g,l,r,(accuracy q).mpr valid,mt (accuracy _).mp late,
    (price _).2.2,cost_of_level pos stage,?_⟩
  rw [raw s P z f inj,ite_eq_left sat]
  exact (combined_half wide pos).2.2.2.2.1

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.final_run
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.identity_bill
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.invoice
