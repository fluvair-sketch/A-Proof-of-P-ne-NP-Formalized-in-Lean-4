import PivotMirror

/-! Use a real, earlier FORBID for each reflection. It prevents
satisfying the positive commit by simply setting its output high.
The statement does not impose the cubic cap on the gate table. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Tickets (two)
open CoastlineQ.NativeJoin (prior_at heads_available Old heads letters)
open Verdict (pack rule)
open PNPBlueprint.FixedAlternation.NativeSafety (uniformCompactDomain_own fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k pad j t H : ℕ} {D : TM k} {P : Packet} {r y c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
variable {F : Verdict.Rule P.D.toTM} {b : Bool}
open CoastlineQ.NativeJoin (Loc)

def anchor (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old) (z : Bits) :=
  z∈CoastlineQ.Quant.rows P ∧
    decodeTrialBits (k:=2) P.w P.state z=some (.forbid (Stop.clip P.w (t+1))
      (Stop.project P.w (Staged.after P m v)) a (Staged.contents P m a v))
theorem pin (w : Triple P F H r t m a v) (h : Stop.Codec P) :
    ∃ z, anchor P t m a v z :=
  Stop.spelling h (t+1) (Staged.after P m v) _ _ (Stop.closureBound w.decoded)

theorem silent (c : anchor P t m a v y) (F : Verdict.Rule P.D.toTM) :
    weight P F y=0 := by
  rw [weight,ite_eq_right]
  rintro ⟨_,_,_,_,_,q,_⟩
  rw [c.2] at q
  cases q
theorem pin_low (w : Triple P F H r t m a v)
    (p : anchor P t m a v y) (h : clears P.D P.w P.d P.cfg P.state C y) :
    (C.eval? (post P t m a v)).getD false≠true := by
  have l := w.step.2.1
  have q : Stop.clip P.w (t+1)≤P.d ∧
      (Stop.project P.w (Staged.after P m v)).state=P.D.toTM.qhalt ∧
      distinctB a=true ∧ dangerB a (Staged.contents P m a v)=true :=
    ⟨(Stop.clipLe _ _).trans l.1,w.step.2.2,l.2.2.1,w.danger⟩
  rw [clears,testTrialBits_valid _ _ _ _ _ _ _ _ p.2] at h
  simp only [testTrial,ite_eq_left q] at h
  change (!(C.eval? (query P.D P.w (Stop.clip P.w (t+1))
    (Stop.project P.w (Staged.after P m v)) a (Staged.contents P m a v))).getD false)=true at h
  rw [Stop.sameQuery] at h
  intro e
  unfold post at e
  rw [e] at h
  contradiction

theorem mirror_iff (w : Triple P F H r t m (targets m b) (olds v b))
    (p : anchor P t m (targets m b) (olds v b) y)
    (h : clears P.D P.w P.d P.cfg P.state C y) :
    clears P.D P.w P.d P.cfg P.state C r ↔ ¬dual P t m v C := by
  rw [clears,testTrialBits_valid _ _ _ _ _ _ _ _ w.decoded,Stop.transition P]
  constructor
  · intro ok u
    exact pin_low w p h (ok w.step.2.1 ((paired w.head b).mpr u))
  exact fun bad _ ol => False.elim (bad ((paired w.head b).mp ol))

theorem ahead {m : Meta (pack D pad).D.toTM.Q} {U : Finset Bits} (l : rows (page D pad) U)
    (u : Cut.ghost (pack D pad) (rule D) 0 r) (p : anchor (pack D pad) t m a v y) :
    y∈prior U (order D pad) r := by
  have len : y.length=Shore.width (page D pad) :=
    (show y.length=trialBitLength 2 (pack D pad).w from p.1).trans (packet_length _ _).symm
  exact Finset.mem_filter.mpr ⟨(l _).mpr len,
    ordered (P:=pack D pad) (F:=rule D) (p:=page D pad) len
      (lt_of_eq_of_lt (silent p (rule D)) (lt_trans Nat.zero_lt_one (timed.mp u)))⟩

end
end KnotRoundTrip.Next.Shore.Pivot
