import OwnCubeRefundBundle

/-! Reuse may cross the two original ports. Repackage any
finite family with the correct aggregate as a genuine Joint on
the old Run. The L errors stay individual and the two G postings
change by opposite amounts. Their sum, which is what the original
precision predicate tests, stays identical. -/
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

variable {s : Supply} {n d q : ℕ}
    (w : PNP.ArithmeticTransfer.Joint s n) (parts : Fin d → Piece (3*n))

def Replaces := (∑ i, (parts i).matrix)=material w.first+material w.second

theorem reprice (records : Replaces w parts) :
    ∃ v : PNP.ArithmeticTransfer.Joint s n, v.run=w.run ∧
      v.first.L=w.first.L ∧ v.second.L=w.second.L ∧
      v.first.G+v.second.G=w.first.G+w.second.G ∧
      (∀ q, v.precise q ↔ w.precise q) ∧ ∀ q, v.charge q=sumCost parts q := by
  let a : Bill (E:=3*n) (PNP.KernelTensor.matrix s.middle n+w.run.F-w.run.Zhat) :=
    ⟨d,parts,w.first.G-material w.second,w.first.L,by
      apply w.first.identity.trans
      rw [show (∑ i, (parts i).matrix)=_ from records]
      change material w.first+w.first.G+w.first.L=_
      abel⟩
  let b : Bill (E:=3*n) (w.run.Zhat-w.run.F) :=
    ⟨0,fun i => i.elim0,w.second.G+material w.second,w.second.L,by
      apply w.second.identity.trans
      simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_add]
      change material w.second+w.second.G+w.second.L=_
      abel⟩
  have g : a.G+b.G=w.first.G+w.second.G := by
    change w.first.G-material w.second+(w.second.G+material w.second)=_
    abel
  refine ⟨⟨w.run,a,b⟩,rfl,rfl,rfl,g,fun k => ?_,fun k => ?_⟩
  · unfold PNP.ArithmeticTransfer.Joint.precise
    dsimp only
    rw [g]
  change sumCost parts k+b.price k=sumCost parts k
  have free : b.price k=0 := by simp [b,Bill.price]
  rw [free,Nat.add_zero]

theorem diagonal (same : Replaces w parts) :
    (1 : Square (3*n)) = (∑ i, (parts i).matrix) +
      (w.first.G+w.second.G)+(w.first.L+w.second.L) := by
  have total :=
    congrArg₂ (·+·) w.first.identity w.second.identity
  have shape : (1 : Square (3*n)) =
      (PNP.KernelTensor.matrix s.middle n+w.run.F-w.run.Zhat)+(w.run.Zhat-w.run.F) := by
    rw [PNP.KernelTensor.matrix_eq s.legal];abel
  refine shape.trans (total.trans ?_)
  rw [show (∑ i, (parts i).matrix)=_ from same]
  change (material w.first+w.first.G+w.first.L)+(material w.second+w.second.G+w.second.L)=_
  abel

theorem lower (pos : 0<n) (precision : 4*(3*n)≤q) (ok : w.precise q)
    (records : Replaces w parts) :
    q*2^(3*n)≤rankCost parts q := by
  obtain ⟨high,small⟩ := PNP.Analytic.det_window _ ok.2
    (PNP.Replay.window (show 1≤3*n by omega) precision)
  have least := PNP.WeightedDet.bound q (fun i => (parts i).height)
    (fun i => (parts i).matrix) (w.first.G+w.second.G) (w.first.L+w.second.L)
    (fun i => (parts i).clears) ok.1 (diagonal w parts records) high small
  rw [Fintype.card_fin] at least
  exact least

theorem shared (pos : 0<n) (precision : 4*(3*n)≤q) (ok : w.precise q)
    (net : Network w) :
    q*2^(3*n)≤rankCost net.parts q ∧ rankCost net.parts q≤sumCost net.parts q ∧
    ∃ v : PNP.ArithmeticTransfer.Joint s n, v.run=w.run ∧ v.precise q ∧
      v.charge q=sumCost net.parts q := by
  obtain ⟨v,run,_,_,_,acc,price⟩ := reprice w net.parts net.same
  exact ⟨lower w net.parts pos precision ok net.same,rank_le _ _,
    v,run,(acc q).mpr ok,price q⟩

theorem no_net_gain (pos : 0<n) (precision : 4*(3*n)≤q) (ok : w.precise q)
    (exact : w.charge q=q*2^(3*n)) (net : Network w) :
    w.charge q≤rankCost net.parts q ∧ w.charge q≤sumCost net.parts q := by
  obtain ⟨a,b,_⟩ := shared w pos precision ok net
  rw [exact]
  exact ⟨a,a.trans b⟩

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.reprice
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.diagonal
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.lower
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.shared
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.no_net_gain
