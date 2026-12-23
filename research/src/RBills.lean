import RRegistry
import VLDuoEndpoint
import VLSignalReader

/-! The observed rise is an actual failed Single.law row. No
candidate-completeness assumption is used to infer the row failure.
The old charge and the extra congruences are kept separate. -/
namespace KnotRoundTrip.Next.Register
open Complexity Complexity.SAT BarrierRoundTrip PNP
open PNP.TriangleSimulation (Probe)
open VerifierLift
open Edge (W Y Good)
open scoped Classical
noncomputable section

def bit (c : Probe) (q : LivePairs.Query) : ℕ := if Y c q.1 q.2 then 1 else 0

variable {c : Probe} {x a : W} {b : Bool}
theorem fails (g : Good c) (jump : Edge.change c x a b) : ¬ Single.law (bit c) (x,a) := by
  let u : LivePairs.Query := (x,a)
  obtain ⟨n,t⟩ := (Edge.changed _ _ _ _).mp jump
  have top : bit c u=0 := ite_eq_right n
  have child : bit c (VerifierLift.Local.next u b)=1 := ite_eq_left t
  intro ok
  change Single.law (bit c) u at ok
  unfold Single.law Single.left Single.right at ok
  by_cases h : VerifierLift.Local.height u=0
  · have e := (VerifierLift.Local.last h).mpr
      (VerifierLift.Local.parent (u:=u) b (g.upper _ _ t))
    have pos : Single.leaf u=1 := ite_eq_left e
    rw [top,ite_eq_left h,ite_eq_left h,pos] at ok
    omega
  rw [top,ite_eq_right h,ite_eq_right h] at ok
  cases b <;> rw [child] at ok <;> simp at ok

def run (c : Probe) (x a : W) := Signal.run (Signal.check (bit c) (x,a))
def Rates (c : Probe) (x a : W) :=
  let T := VerifierLift.tensor (Signal.check (bit c) (x,a))
  IsLeast {r | VerifierLift.Width T r} 20 ∧
  IsLeast {p | VerifierLift.Pay T 24 p} 480 ∧
  Signal.positive (bit c) (x,a) ∧
  IsLeast (Signal.costs true true 24 (run c x a)) 1538 ∧
  (∀ h<24, IsLeast (Duo.costs false true 24 (Duo.point (Duo.tune h)) (run c x a)) (1536+h)) ∧
  (∀ s : Weaving.Supply, IsLeast (Signal.payments s (run c x a) 24 false) 1536 ∧
    (∀ t : ArithmeticTransfer.Joint s 2, t.precise 24 → 1536≤t.charge 24))

theorem measured (g : Good c) (j : Edge.change c x a b) : Rates c x a := by
  have bad := fails g j
  obtain ⟨p,q,r,t⟩ := (Signal.outcome (bit c) (x,a)).2 bad
  have size : Signal.count (Signal.check (bit c) (x,a))=1 := by
    unfold Signal.count Signal.check
    simp [bad]
  have e : DefectBill.change (run c x a)=Signal.delta 1 :=
    (Signal.actual_run _).trans (congrArg Signal.delta size)
  exact ⟨p,q,r,t,(Duo.all_24 e).1,fun s => ⟨Signal.unmodified s _ (by decide),
    fun u h => ArithmeticTransfer.joint_lower u (by decide) (by decide) h⟩⟩

theorem unaltered (c : Probe) (x a : W) :
    ∃ t : Replay.Book 6, t.run=run c x a ∧ Replay.Accurate t 24 ∧ t.total 24=1536 := by
  obtain ⟨r,_,_,_,_,f⟩ := VerifierLift.Residue.fixed_spec (run c x a)
  exact ⟨_,r,(f 24).1,(f 24).2.2.2.1⟩
end
end KnotRoundTrip.Next.Register
