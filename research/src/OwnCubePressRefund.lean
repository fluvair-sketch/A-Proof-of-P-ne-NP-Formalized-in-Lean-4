import OwnCubePressTrigger

/-! Retain the right reader's actual marked matrix, with arbitrary
factorization and the original aggregate error. A repricing of that
same matrix makes the upper limit on the refund exact. No initial
rank assumption on the left bill is used. -/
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

namespace Shared
open PNP.Transfer (Reader)
open _root_.Weave.Anchored (Rows Accepts)
open Refund (material)
variable {E u k b : ℕ} {L : Layout} {U : Rows} {a r : Reader}
    {s : Supply} {S : Finset (Slot (3*u))}

theorem normalize {X : Square E} (v : Bill (E:=E) X) (Y : Finset (Slot E))
    (bill : material v=diag Y) :
    ∃ w : Bill (E:=E) X, material w=material v ∧ w.G=v.G ∧ w.L=v.L ∧
      ∀ q, w.price q=q*Y.card := by
  obtain ⟨p,g,l,cost⟩ := diagonal_bill Y
  have sum := p.identity
  rw [g,l,add_zero,add_zero] at sum
  have equal : material v=material p := bill.trans sum
  have id : X=material p+v.G+v.L :=
    v.identity.trans (congrArg (fun M => M+v.G+v.L) equal)
  exact ⟨⟨p.count,p.parts,v.G,v.L,id⟩,equal.symm,rfl,rfl,cost⟩

theorem floor (v : PNP.ArithmeticTransfer.Joint s u)
    (right : material v.second=diag Sᶜ) (positive : 0<u) (bits : 4*(3*u)≤k)
    (yes : v.precise k) : k*S.card≤v.first.price k := by
  obtain ⟨w,_,g,l,fee⟩ := normalize v.second _ right
  let d : PNP.ArithmeticTransfer.Joint s u := ⟨v.run,v.first,w⟩
  have ok : d.precise k := by
    unfold PNP.ArithmeticTransfer.Joint.precise
    dsimp only [d]
    rw [g,l];exact yes
  have low := PNP.ArithmeticTransfer.joint_lower d positive bits ok
  change k*2^(3*u)≤v.first.price k+w.price k at low
  have number := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at number
  rw [fee] at low
  have paid := (congrArg (k*·) number).trans_le low
  rw [Nat.mul_add] at paid
  exact Nat.le_of_add_le_add_right paid

theorem protected_floor (blind : Binary.BlindAt u) (legal : Accepts U)
    (left : side L U a false) (right : side L U r true) (paid : Tags r (3*u) b)
    (v : PNP.ArithmeticTransfer.Joint s u) (use : material v.second=actual (3*u) r)
    (pos : 0<u) (bits : 4*(3*u)≤k) (ok : v.precise k) :
    k*lowerCost (3*u) b ≤ v.first.price k := by
  have high := lower_bound blind legal left right paid
  rw [←number] at high
  rw [grid legal left right] at use
  exact (Nat.mul_le_mul_left _ high).trans (floor v use pos bits ok)

theorem tagged_payment (L : Layout) (U : Rows) (s : Supply) (H : Run (3*u))
    (legal : Accepts U) (real : Realized L U b S) (read : H.Zhat-H.F=mask S) :
    ∃ (a r : Reader) (w : PNP.ArithmeticTransfer.Joint s u),
      side L U a false ∧ side L U r true ∧ Tags r (3*u) b ∧ slots (3*u) a r=S ∧
      w.run=H ∧ material w.first=diag S ∧ material w.second=actual (3*u) r ∧
      w.first.G= -broadcast S ∧ w.second.G=broadcast S ∧ w.first.L=0 ∧ w.second.L=0 ∧
      ∀ k, w.precise k ∧ w.first.price k=k*S.card ∧
        w.second.price k=k*(Sᶜ).card ∧ w.charge k=k*2^(3*u) := by
  obtain ⟨a,r,left,right,proper,set⟩ := real
  have eq := (grid legal left right (3*u)).trans (congrArg (fun T => diag Tᶜ) set)
  obtain ⟨w,run,g,h,l,c,fee⟩ := recover_mask s H S read
  have mat : material w.second=diag Sᶜ := by
    have id := w.second.identity
    rw [h,c,add_zero] at id
    have target : w.run.Zhat-w.run.F=diag Sᶜ+broadcast S := by
      rw [run,read,(split_mask S).2]
    exact add_right_cancel (id.symm.trans target)
  have first : material w.first=diag S := by
    have id := Refund.original_diagonal w
    rw [mat,g,h,l,c,neg_add_cancel,zero_add,add_zero,add_zero] at id
    have total : (1:Square (3*u))=diag S+diag Sᶜ := by
      obtain ⟨one,two⟩ := split_mask S
      exact (sub_eq_iff_eq_add.mp one).trans (by rw [two];abel)
    exact add_right_cancel (id.symm.trans total)
  exact ⟨a,r,w,left,right,proper,set,run,first,mat.trans eq.symm,g,h,l,c,fee⟩

end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.normalize
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.floor
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.protected_floor
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.tagged_payment
