import OwnCubePressMask

/-! The two exact targets share the very same open-row matrix B
with opposite signs. Transfer exactly B between the two G entries.
This buys the precision of the original criterion at all q at once. -/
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

open VerifierLift
open Refund.WeaveBack (Regular)
variable {E u : ℕ} (S : Finset (Slot E))

def diag : Square E := Matrix.of fun i j => if i∈S ∧ i=j then 1 else 0
def broadcast : Square E := Matrix.of fun i _ => if i∈S then 1 else 0

theorem diagonal_bill :
    ∃ w : Bill (E:=E) (diag S), w.G=0 ∧ w.L=0 ∧ ∀ q, w.price q=q*S.card := by
  apply Port.support_bill
  · intro i h j
    simp [diag,h]
  intro i j
  refine ⟨if i∈S ∧ i=j then 1 else 0,?_⟩
  by_cases a : i∈S ∧ i=j <;> simp [diag,a]

theorem split_mask :
    (1:Square E)-mask S=diag S-broadcast S ∧ mask S=diag Sᶜ+broadcast S := by
  constructor <;> ext i j <;> by_cases a : i∈S <;> by_cases c : i=j <;>
    simp [mask,diag,broadcast,a,c] <;> split <;> simp_all

theorem post {X Y : Square E} (D : Square E) (eq : X=Y+D)
    (r : Bill (E:=E) Y) (g : r.G=0) (l : r.L=0) :
    ∃ v : Bill (E:=E) X, v.G=D ∧ v.L=0 ∧ v.price=r.price := by
  have id := r.identity
  rw [g,l,add_zero,add_zero] at id
  exact ⟨⟨r.count,r.parts,D,0,by rw [eq,←id,add_zero]⟩,rfl,rfl,rfl⟩

variable (s : Supply) (r : Run (3*u)) (A : Finset (Slot (3*u)))

theorem recover_mask (read : r.Zhat-r.F=mask A) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u, w.run=r ∧
      w.first.G= -broadcast A ∧ w.second.G=broadcast A ∧
      w.first.L=0 ∧ w.second.L=0 ∧
      ∀ q, w.precise q ∧ w.first.price q=q*A.card ∧
        w.second.price q=q*Aᶜ.card ∧ w.charge q=q*2^(3*u) := by
  obtain ⟨left,right⟩ := split_mask A
  have T : PNP.KernelTensor.matrix s.middle u+r.F-r.Zhat=diag A+ -broadcast A := by
    rw [PNP.KernelTensor.matrix_eq s.legal,←sub_eq_add_neg,←left,←read];abel
  obtain ⟨a,ag,al,ac⟩ := diagonal_bill A
  obtain ⟨c,cg,cl,cc⟩ := diagonal_bill Aᶜ
  obtain ⟨l,lg,ll,lp⟩ := post _ T a ag al
  obtain ⟨v,vg,vl,vp⟩ := post _ (read.trans right) c cg cl
  refine ⟨⟨r,l,v⟩,rfl,lg,vg,ll,vl,fun q => ⟨?_,(congrFun lp q).trans (ac q),
    (congrFun vp q).trans (cc q),?_⟩⟩
  · change PNP.Determinant.Divisible q (l.G+v.G) ∧ ∀ i j, |(l.L+v.L) i j|≤1/(2:ℝ)^q
    rw [lg,vg,ll,vl,neg_add_cancel,zero_add]
    exact ⟨fun _ _ => ⟨0,by simp⟩,fun _ _ => by simp⟩
  change l.price q+v.price q=_
  rw [lp,vp,ac,cc,←Nat.mul_add,Finset.card_add_card_compl,Fintype.card_fin]

theorem exact_price (pos : 0<u) (read : r.Zhat-r.F=mask A) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u, w.run=r ∧ Regular s w ∧
      ∀ q, w.precise q ∧ w.charge q=q*(2^(3*u)+(if A.Nonempty then 1 else 0)) ∧
        ∀ v : PNP.ArithmeticTransfer.Joint s u, v.run=r → Regular s v → w.charge q≤v.charge q := by
  have input : PNP.Determinant.Dyadic 0 (DefectBill.change r) := by
    unfold DefectBill.change
    rw [read];exact integer A
  have extra : DefectBill.excess r=if A.Nonempty then 1 else 0 := by
    rw [DefectBill.excess,DefectBill.change,read,defect A (by omega)]
  obtain ⟨w,run,⟨l,r',h,k⟩,price⟩ := DefectBill.optimal r input
  refine ⟨LapPrice.joint s w,run,⟨l,h,r',k⟩,fun q => ?_⟩
  obtain ⟨_,_,cost,least⟩ := price q
  rw [extra] at cost
  refine ⟨?_,cost,fun v eq good =>
    least v.toBook eq ⟨good.1,good.2.2.1,good.2.1,good.2.2.2⟩⟩
  constructor
  · change PNP.Determinant.Divisible q (w.first.G+w.second.G)
    rw [l,r',zero_add];exact fun _ _ => ⟨0,by simp⟩
  intro i j
  change |(w.first.L+w.second.L) i j|≤_
  rw [h,k,zero_add]
  simp

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.split_mask
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.recover_mask
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.exact_price
