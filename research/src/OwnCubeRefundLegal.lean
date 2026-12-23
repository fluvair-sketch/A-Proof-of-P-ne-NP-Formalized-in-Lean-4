import OwnCubeRefundLedger

/-! Three actual Joint bills, in the same units, for one and
the same raw history. Combine the first table's pieces, then
allow the two G postings to cancel as the original rule permits.
The second optimization recovers exactly one more unit of width. -/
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
variable {p : Bits} {n u : ℕ} {T : Finset Bits} {F : Bits → Bits}
    (s : Supply) (P : Pairs p n) (z : Bits) (f : Slot (3*u) → Input n)
    (b : Fin (4*(3*u)) → Fin n)

def Combined (r : Run (3*u)) :=
  ∃ w : PNP.ArithmeticTransfer.Joint s u,
    w.run=r ∧ material w.first=1 ∧ material w.second=0 ∧
    w.first.G= -allOn (3*u) ∧ w.second.G=allOn (3*u) ∧ w.first.L=0 ∧ w.second.L=0 ∧
    ∀ q, w.precise q ∧ w.charge q=q*2^(3*u)

theorem fuse (inj : Function.Injective f) (sat : z∈Complexity.SAT.language) :
    Combined s (history s P z f) := by
  let r := history s P z f
  obtain ⟨first,second⟩ := targets s P z f inj sat
  let a : Bill (E:=3*u) (PNP.KernelTensor.matrix s.middle u+r.F-r.Zhat) :=
    ⟨1,fun _ => full_width _ (integer_I _),-allOn (3*u),0,by
      rw [first,Fin.sum_univ_one,Piece.matrix,full_width]
      dsimp only
      rw [one_mul,off];abel⟩
  let c : Bill (E:=3*u) (r.Zhat-r.F) :=
    ⟨0,fun i => i.elim0,allOn (3*u),0,by
      rw [second];simp⟩
  have paid : material a=1 := by
    change (∑ _ : Fin 1, (full_width _ (integer_I (3*u))).matrix)=_
    rw [Fin.sum_univ_one,Piece.matrix,full_width];simp
  have empty : material c=0 := by simp [material,c]
  refine ⟨⟨r,a,c⟩,rfl,paid,empty,rfl,rfl,rfl,rfl,fun q => ⟨?_,?_⟩⟩
  · change Divisible q (-allOn (3*u)+allOn (3*u)) ∧
      ∀ i j, |((0 : Square (3*u))+0) i j| ≤ 1 / (2:ℝ)^q
    rw [neg_add_cancel]
    exact ⟨fun _ _ => ⟨0,by simp⟩,fun _ _ => by simp⟩
  change a.price q+c.price q=_
  simp [a,c,Bill.price,full_width]

theorem legal_refund (sel : Selected s P F T z f b) (sat : z∈Complexity.SAT.language)
    (positive : 0<u) :
    let M := 2^(3*u)
    let run := history s P z f
    Straight s run (2*(M-1)) ∧ Straight s run M ∧ Combined s run ∧
    (∀ q, IsLeast {a : ℕ | ∃ w : PNP.ArithmeticTransfer.Joint s u,
      w.run=run ∧ Regular s w ∧ w.charge q=a} (q*(M+1))) ∧
    ∀ q, 4*(3*u)≤q → IsLeast {a : ℕ | ∃ w : PNP.ArithmeticTransfer.Joint s u,
      w.run=run ∧ w.precise q ∧ w.charge q=a} (q*M) := by
  have inj := sel.matching.distinct
  obtain ⟨w,g,l,price,_⟩ := separate_price s P f b sel
  obtain ⟨v,vg,vl,net⟩ := complete_price (net_integer (3*u))
  have last := fuse s P z f inj sat
  refine ⟨old_price s P z f inj sat w g l price,old_price s P z f inj sat v vg vl net,
    last,no_errors_min s P z f inj sat positive,fun q bits => ?_⟩
  obtain ⟨a,atRun,_,_,_,_,_,_,final⟩ := last
  refine ⟨⟨a,atRun,(final q).1,(final q).2⟩,?_⟩
  rintro _ ⟨test,_,ok,rfl⟩
  exact PNP.ArithmeticTransfer.joint_lower test positive bits ok

theorem net_recovery (sel : Selected s P F T z f b) (sat : z∈Complexity.SAT.language)
    (positive : 0<u) :
    let M := 2^(3*u)
    ∃ a c d : PNP.ArithmeticTransfer.Joint s u,
      a.run=history s P z f ∧ c.run=a.run ∧ d.run=a.run ∧
      ∀ q, a.precise q ∧ c.precise q ∧ d.precise q ∧
        a.charge q=q*(2*(M-1)+1) ∧ c.charge q=q*(M+1) ∧ d.charge q=q*M ∧
        a.charge q=c.charge q+q*(M-2) ∧ c.charge q=d.charge q+q := by
  obtain ⟨⟨a,r₁,_,validA,_,_,paidA⟩,⟨c,r₂,_,validC,_,_,paidC⟩,
    ⟨d,r₃,_,_,_,_,_,_,ok⟩,_⟩ := legal_refund s P z f b sel sat positive
  refine ⟨a,c,d,r₁,r₂.trans r₁.symm,r₃.trans r₁.symm,fun q =>
    ⟨validA q,validC q,(ok q).1,paidA q,paidC q,(ok q).2,?_,?_⟩⟩
  · have big : 2≤2^(3*u) := Nat.one_lt_two_pow (show 3*u≠0 by omega)
    rw [paidA,paidC,←Nat.mul_add]
    exact congrArg (q*·) (by omega)
  rw [paidC,(ok q).2,Nat.mul_add,Nat.mul_one]
end WeaveBack

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.fuse
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.legal_refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.net_recovery
