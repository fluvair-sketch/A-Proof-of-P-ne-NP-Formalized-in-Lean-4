import OwnCubeRefundIncrement

/-! One closing operation is used both to separate the input
pairs and to produce the odd diagonal. The input comparisons
have a strict discount if only their individual prices are
totaled. The complete additive Joint has a different price.
All statements are on one fixed source and its final Run. -/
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

variable {p : Bits} {n u : ℕ} {s : Supply} {P : Pairs p n} {z : Bits}
    {f : Slot (3*u) → Input n} {b : Fin (4*(3*u)) → Fin n}
    {F : Bits → Bits} {T : Finset Bits}

structure Settled (s : Supply) (P : Pairs p n) (z : Bits) (f : Slot (3*u) → Input n)
    (q : ℕ) (w : PNP.ArithmeticTransfer.Joint s u) : Prop where
  timeline : w.run=Switch.run s P z f (n+n+1)
  first : material w.first=0
  second : material w.second=value s P z f q
  error : w.first.G+w.second.G=1-value s P z f q
  exact : w.first.L=0 ∧ w.second.L=0
  now : w.precise q
  later : w.precise (q+1) ↔ z∉Complexity.SAT.language
  total : w.charge q=q*2^(3*u)
  lower : ∀ sources : Network w, q*2^(3*u)≤rankCost sources.parts q

theorem settle (s : Supply) (P : Pairs p n) (z : Bits) (f : Slot (3*u) → Input n)
    (inj : Function.Injective f) (pos : 0<u) (q : ℕ) (bits : 4*(3*u)≤q) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u, Settled s P z f q w := by
  obtain ⟨int,yes,high,_⟩ := deliver s P z f inj (by omega) (by omega : 2≤q)
  obtain ⟨w,time,a,d,g,l,r,acc,cost⟩ :=
    identity_bill s _ int _ (final_run s P z f inj)
  have ok := (acc _).mpr yes
  exact ⟨w,⟨time,a,d,g,⟨l,r⟩,ok,(acc _).trans high,(cost _).2.2,
    fun net => (shared w pos bits ok net).1⟩⟩

def NetResult (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (b : Fin (4*(3*u)) → Fin n) (z : Bits) :=
  multiply s P f b=PNP.KernelTensor.matrix s.middle u ∧
  multiply s P f b=answers s P z f (n+n+1) ∧
  driver s P z f=answers s P z f (n+n)+answers s P z f (n+n)-multiply s P f b ∧
  (∀ a i j, test s P f b a i j=
    if query s P z (f i) (b a)=query s P z (f j) (b a) then 1 else 0) ∧
  ∃ bills : ∀ a, Bill (E:=3*u) (test s P f b a),
    (∀ i, (bills i).G=0 ∧ (bills i).L=0) ∧
    ∀ q, 4*(3*u)≤q →
      prepay s P f b bills q≤q*(1+24*u) ∧ prepay s P f b bills q<q*2^(3*u) ∧
      (value s P z f q).rank=2^(3*u) ∧ (halves (value s P z f q)).rank=2^(3*u) ∧
      halves (value s P z f q)+halves (value s P z f q)=value s P z f q ∧
      (delta s P z f q).rank=(if z∈Complexity.SAT.language then 1 else 0) ∧
      ∃ w : PNP.ArithmeticTransfer.Joint s u, Settled s P z f q w ∧
        ∀ sources : Network w, prepay s P f b bills q<rankCost sources.parts q

theorem settle_product (sel : Selected s P F T z f b) (high : 2≤u)
    (other : Bits) : NetResult s P f b other := by
  have inj := sel.matching.distinct
  have identity := product s P f b sel
  have full := (final s P other f inj).symm
  obtain ⟨bills,zero,cheap⟩ := discount s P f b (by omega)
  refine ⟨identity.trans (PNP.KernelTensor.matrix_eq s.legal u).symm,
    identity.trans full,by rw [formula_driver,identity,full],actual_factor s P other f b,
    bills,zero,fun q bits => ?_⟩
  obtain ⟨upper,less⟩ := cheap q (by omega)
  obtain ⟨_,_,_,width,halves,restore⟩ := deliver s P other f inj (by omega) (by omega : 2≤q)
  obtain ⟨w,valid⟩ := settle s P other f inj (by omega) q bits
  rw [show 1+2*(4*(3*u))=1+24*u by omega] at upper
  exact ⟨upper,less,width,halves,restore,
    (increment s P other f inj (by omega) (by omega : 2≤q)).2.2,
    w,valid,fun sources => less.trans_le (valid.lower sources)⟩

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.settle
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.settle_product
