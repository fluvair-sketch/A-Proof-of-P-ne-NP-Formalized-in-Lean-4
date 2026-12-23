import OwnCubeRefundDouble

/-! An explicit demonstration of reusing one set of previously
funded rows for both bills. A single Source is charged once,
without charging either transfer matrix as a second input.
The two original totals are the actual matrices at depth k. -/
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
local notation "A" => first s P z f

structure Exact (k : ℕ) (w : PNP.ArithmeticTransfer.Joint s u) : Prop where
  record : w.run=Switch.run s P z f k
  first_rows : material w.first=A k
  second_rows : material w.second=B k
  valid : ∀ q, w.precise q
  priceA : ∀ q, w.first.price q=q*(Switch.fixup s P z f k).card
  priceB : ∀ q, w.second.price q=q*(Switch.paid s P z f k).card
  cost : ∀ q, w.charge q=q*2^(3*u)

theorem paid_once (k : ℕ) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u, Exact s P z f k w := by
  let r := Switch.run s P z f k
  let t := Switch.level n z k
  obtain ⟨orig,fast⟩ := Switch.actual_run s P z f k
  have table : r.Zhat-r.F=B k := by
    unfold r
    rw [orig,fast,IndexSAT.shared,Switch.read]
  have difference : PNP.KernelTensor.matrix s.middle u+r.F-r.Zhat=A k := by
    rw [PNP.KernelTensor.matrix_eq s.legal,first,←table];abel
  have yesA : ∃ a : Bill (E:=3*u) (PNP.KernelTensor.matrix s.middle u+r.F-r.Zhat),
      a.G=0 ∧ a.L=0 ∧ ∀ q, a.price q=q*(Switch.fixup s P z f k).card := by
    unfold r
    rw [orig,fast,Switch.fixup,Switch.paid_eq]
    exact IndexSAT.left s P f t
  have yesB : ∃ b : Bill (E:=3*u) (r.Zhat-r.F),
      b.G=0 ∧ b.L=0 ∧ ∀ q, b.price q=q*(Switch.paid s P z f k).card := by
    unfold r
    rw [orig,fast,Switch.paid_eq]
    exact IndexSAT.right s P f t
  obtain ⟨a,ag,al,costA⟩ := yesA
  obtain ⟨b,bg,bl,costB⟩ := yesB
  have ac : material a=A k := by
    have eq := a.identity
    rw [ag,al,add_zero,add_zero] at eq
    exact eq.symm.trans difference
  have bc : material b=B k := by
    have eq := b.identity
    rw [bg,bl,add_zero,add_zero] at eq
    exact eq.symm.trans table
  refine ⟨⟨r,a,b⟩,⟨rfl,ac,bc,Port.Board.exact_joint s r a b ag al bg bl,costA,costB,fun q => ?_⟩⟩
  change a.price q+b.price q=_
  rw [costA,costB,←Nat.mul_add,Switch.fixup,Switch.paid_eq]
  exact congrArg (q*·) (IndexSAT.accounting s P f t)

def split (old k : ℕ) : Source (3*u) where
  width := 2^(3*u)
  uses := 1
  input := stock s P z f old
  giveA := fun _ => A k*release s P z f old
  giveB := fun _ => B k*release s P z f old

theorem full (old k : ℕ) :
    (split s P z f old k).sideA=A k ∧ (split s P z f old k).sideB=B k ∧
    (split s P z f old k).total=1 := by
  have computed (D : Square (3*u)) :
      ∑ _ : Fin 1, D*release s P z f old*stock s P z f old=D := by
    rw [Fin.sum_univ_one,mul_assoc,(invert s P z f old).2,mul_one]
  have left : (split s P z f old k).sideA=A k := computed _
  have right : (split s P z f old k).sideB=B k := computed _
  exact ⟨left,right,by rw [Source.total,left,right,first,sub_add_cancel]⟩

theorem share (old k : ℕ) {w : PNP.ArithmeticTransfer.Joint s u}
    (real : Exact s P z f k w) :
    ∃ net : Network w, net.count=1 ∧
      (∀ i, net.source i=split s P z f old k) ∧
      (∀ q, sumCost net.parts q=w.charge q) ∧ (∀ q, rankCost net.parts q=w.charge q) := by
  obtain ⟨la,lb,all⟩ := full s P z f old k
  have clear : Dyadic 0 (split s P z f old k).total := by
    rw [all]
    intro i j
    exact ⟨if i=j then 1 else 0,by by_cases eq : i=j <;> simp [Matrix.one_apply,eq]⟩
  let net : Network w :=
    { count := 1
      source := fun _ => split s P z f old k
      height := fun _ => 0
      clear := fun _ => clear
      first := by rw [real.first_rows,Fin.sum_univ_one,la]
      second := by rw [real.second_rows,Fin.sum_univ_one,lb] }
  refine ⟨net,rfl,fun _ => rfl,fun q => ?_,fun q => ?_⟩
  · rw [real.cost]
    change (∑ _ : Fin 1, (q+0)*2^(3*u))=_
    rw [Fin.sum_univ_one,Nat.add_zero]
  rw [real.cost]
  change (∑ _ : Fin 1, (q+0)*((split s P z f old k).fold 0 clear).matrix.rank)=_
  rw [Fin.sum_univ_one,Nat.add_zero,Source.net,all,Matrix.rank_one,Fintype.card_fin]

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.paid_once
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.full
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.share
