import OwnCubePressSource
import OwnCubeRefundLegal

/-! The trigger and the two positive refunds are on the same comparison
history. The aggregate error on the final bill is the original one.
The minimum is among all precise Joint certificates for that history. -/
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

open Weave.OddCube (Corner)
open Refund.WeaveBack (history spent)
open Saturation hiding W
variable {p : Bits} {n u : ℕ} {F : Bits → Bits} {T : Finset Bits}
    {s : Supply} {P : Pairs p n} {z : Bits}
    {f : Slot (3*u) → Input n} {b : Fin (4*(3*u)) → Fin n}
    {e : Corner ↪ Slot (3*u)} {R : Bits → Bits}

def Settled (s : Supply) (r : Run (3*u)) :=
  let M := 2^(3*u)
  ∃ a c d : PNP.ArithmeticTransfer.Joint s u,
    a.run=r ∧ c.run=r ∧ d.run=r ∧
    ∀ q, 4*(3*u)≤q →
      a.precise q ∧ c.precise q ∧ d.precise q ∧
      a.charge q=q*(2*(M-1)+1) ∧ c.charge q=q*(M+1) ∧ d.charge q=q*M ∧
      a.charge q=c.charge q+q*(M-2) ∧ c.charge q=d.charge q+q ∧
      d.charge q<c.charge q ∧ c.charge q<a.charge q ∧
      ∀ v : PNP.ArithmeticTransfer.Joint s u, v.run=r → v.precise q → d.charge q≤v.charge q

theorem settles (sel : Refund.Selected s P F T z f b)
    (sat : z∈SAT.language) (big : 2≤u) :
    Settled s (history s P z f) := by
  have size : 4≤2^(3*u) := (by decide : 4≤2^2).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨a,c,d,ar,cr,dr,h⟩ := Refund.WeaveBack.net_recovery s P z f b sel sat (by omega)
  refine ⟨a,c,d,ar,cr.trans ar,dr.trans ar,fun q bits => ?_⟩
  obtain ⟨ha,hc,hd,A,C,D,first,second⟩ := h q
  have gain : 0<q*(2^(3*u)-2) := Nat.mul_pos (by omega) (by omega)
  refine ⟨ha,hc,hd,A,C,D,first,second,by omega,by omega,fun v _ ok => ?_⟩
  rw [D]
  exact PNP.ArithmeticTransfer.joint_lower v (by omega) bits ok

def Recovered (s : Supply) (P : Pairs p n) (z : Bits)
    (f : Slot (3*u) → Input n) (b : Fin (4*(3*u)) → Fin n) :=
  Refund.Active s P z f b ∧
  (∀ d, spent s P f b (4*(3*u))=plane s P z d false f-plane s P z d true f) ∧
  (∀ d, (history s P z f).Zhat-(history s P z f).F=plane s P z d false f) ∧
  Settled s (history s P z f)

theorem returns (group : Refund.OnGroup s P F T z f b)
    (big : 2≤u) (turn : twist P z f e) : Recovered s P z f b := by
  obtain ⟨_,active,_,amount⟩ := sat_forces (e:=e) s P z group big
  have sat := (crossed_iff P z f e group.1.matching.distinct).2.mp turn
  exact ⟨active turn,amount turn,fun d => by
    rw [Refund.WeaveBack.timeline,before],settles group.1 sat big⟩

theorem trigger {c y : Bits} (test : SourceTest R) (valid : p∈Shore.dom)
    (fault : Fault p c y) (group : Refund.OnGroup s P F T (R (pair p c)) f b)
    (big : 2≤u) (e : Corner ↪ Slot (3*u)) :
    let z := R (pair p c)
    z∈SAT.language ∧ mismatch P z f e ∧ twist P z f e ∧ Recovered s P z f b := by
  have yes := from_fault test valid fault
  obtain ⟨mis,tw⟩ := crossed_iff P (R (pair p c)) f e group.1.matching.distinct
  exact ⟨yes,mis.mpr yes,tw.mpr yes,returns group big (tw.mpr yes)⟩

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.settles
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.returns
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.trigger
