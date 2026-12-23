import OwnCubePressRight

/-! Flat costs at every physical time are compatible with either
extreme at the extraction. The history and precision are unchanged.
Only the intermediate factorizations and the second column map vary.
The last bill has to pay for all M directions. -/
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

namespace Charges
open Bundle (Record Process)
open Port (Board)
open Refund (material)
variable {u j l : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board (3*u)} (r : Record q A l B) (s : Supply)
    (H : ℕ → Run (3*u))

def ChargesAt (Z : Square (3*u)) :=
  ∃ (X : ℕ → Square (3*u)) (b : Slot (3*u) → Slot (3*u))
    (w : ℕ → PNP.ArithmeticTransfer.Joint s u) (v : PNP.ArithmeticTransfer.Joint s u),
    (∀ t, Project (X t) ∧ (X t).rank=1) ∧ (∀ i, b i≠i) ∧
    Flat r s H X w ∧ Matches r w id b v ∧
    Allocation s (H (r.clock r.last+2)) Z v

theorem extremes (pos : 0<u)
    (read : ∀ t, (H t).Zhat-(H t).F=mask (opened r t)) :
    ChargesAt r s H 1 ∧ ChargesAt r s H 0 := by
  have large : 2≤3*u := by omega
  constructor
  · obtain ⟨X,b,valid,away,a,c⟩ := rotates r large
    obtain ⟨w,law⟩ := flat r s H X valid
    obtain ⟨v,issued,keep⟩ := connect r s H X (unit _) read law away a
      (c.trans (sub_self _).symm)
    exact ⟨X,b,w,v,valid,away,law,keep,issued⟩
  obtain ⟨X,b,valid,away,a,c⟩ := sends_right r large
  obtain ⟨w,law⟩ := flat r s H X valid
  obtain ⟨v,issued,keep⟩ := connect r s H X (empty _) read law away a
    (c.trans (zero_sub _).symm)
  exact ⟨X,b,w,v,valid,away,law,keep,issued⟩

theorem price (Z : Square (3*u)) (h : ChargesAt r s H Z) :
    ∃ (b : Slot (3*u) → Slot (3*u)) (w : ℕ → PNP.ArithmeticTransfer.Joint s u)
        (v : PNP.ArithmeticTransfer.Joint s u),
      (∀ i, b i≠i) ∧ (∀ t, (w t).run=H t) ∧ v.run=H (r.clock r.last+2) ∧
      Matches r w id b v ∧
      ∀ k, (∀ t, (w t).precise k ∧ (w t).first.price k=k ∧
        (w t).second.price k=k*(2^(3*u)-1) ∧ (w t).charge k=k*2^(3*u)) ∧
        (∀ i, debit r w k i=0 ∧ credit r w k i=0) ∧
        v.precise k ∧ v.first.price k=k*Z.rank ∧
        v.second.price k=k*(2^(3*u)-Z.rank) ∧ v.charge k=k*2^(3*u) := by
  obtain ⟨X,b,w,v,_,away,law,together,out⟩ := h
  exact ⟨b,w,v,away,fun t => (law.1 t).1,out.1,together,
    fun k => ⟨fun t => law.2.1 t k,law.2.2 k,out.2.2.2.2.2.2.2 k⟩⟩

theorem on_actual {n : ℕ} {p z : Bits} (P : Pairs p n)
    (f : Slot (3*u) → Input n) (pos : 0<u) (sat : z∈SAT.language)
    (inj : Function.Injective f) (dir : Bool) :
    let run := fun t => replay s P z f (opened r t) dir
    ChargesAt r s run 1 ∧ ChargesAt r s run 0 :=
  extremes r s _ pos (fun _ =>
    (run_total s P z f _ dir).trans (observed s P z f _ dir inj sat))
end Charges

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.extremes
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.price
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.on_actual
