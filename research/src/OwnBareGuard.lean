import OwnBareLoop
import OwnSliceGuard
import OwnPortBoard

/-! A simple invariant that is closed even on counterfactual read
letters. Its unmarked code will be a genuine witness for Q. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {P : Packet} {Q : P.D.toTM.Q → Prop} {C : RawCircuit}

structure Protection (P : Packet) (Q : P.D.toTM.Q → Prop) : Prop where
  init : Q P.cfg.state
  no : ¬Q P.D.toTM.qhalt
  step : ∀ q i w o, Q q → Q (P.D.toTM.δ q i (fun _ => w) o).1

def Controls (P : Packet) (Q : P.D.toTM.Q → Prop) (C : RawCircuit) :=
  ∀ t m a v, NativeFits P.w t m a → (inv P C t m a v=true ↔ Q m.state)

theorem unclip (read : Controls P Q C) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink)
    (fit : ∀ i, addressAtMost (2^P.w-1) (a i)) : inv P C t m a v=true ↔ Q m.state := by
  have bound (n : ℕ) : Stop.clip P.w n<2^P.w :=
    (Stop.clipBound _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have seen := read (Stop.clip P.w t) (Stop.project P.w m) a v
    ⟨bound _,bound _,bound _,bound _,fit⟩
  have same : inv P C (Stop.clip P.w t) (Stop.project P.w m) a v=inv P C t m a v :=
    congrArg (Binary.observe C) (Stop.sameQuery ..)
  rw [same] at seen
  exact seen

theorem pass (h : Protection P Q) (read : Controls P Q C) (r : Bits) :
    clears P.D P.w P.d P.cfg P.state C r := by
  change testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P C) r=true
  rw [testTrialBits]
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some trial =>
    cases trial with
    | initial a =>
      simp only [testTrial]
      split
      · exact (unclip read _ _ a _ (Stop.initialBound dec)).mpr h.init
      rfl
    | closure t m a v =>
      apply (Stop.transition _ _ _ _ _ _).mpr
      intro act before
      have old := NativeJoin.prior_at before Sum.inl (fun _ _ e => e)
        ((distinctB_correct _).mp act.2.2.1)
      have live : Q m.state := (unclip read t m a _ (Stop.closureBound dec)).mp old
      exact (unclip read _ _ a _ (Stop.closureBound dec)).mpr (h.step _ _ _ _ live)
    | forbid t m a v =>
      simp only [testTrial]
      split
      · rename_i danger
        have no : inv P C t m a v≠true := fun yes =>
          h.no (danger.2.1 ▸ (unclip read t m a v (Stop.forbidBound dec)).mp yes)
        rw [Bool.eq_false_iff.mpr no];rfl
      rfl

theorem raw {j : ℕ} (A : TM j) (pad : ℕ)
    {q : (machine A).toTM.Q → Prop} (proof : Protection (Select.packet A pad) q)
    (read : Controls (Select.packet A pad) q C) (r : Bits) :
    Shore.rawTest (Shore.page A pad) C.encode r=[true] := by
  rw [Shore.worker]
  exact congrArg (fun b => [b]) (pass proof read r)

theorem accepted {j : ℕ} (A : TM j) (pad : ℕ) {q : (machine A).toTM.Q → Prop}
    (proof : Protection (Select.packet A pad) q) (read : Controls (Select.packet A pad) q C)
    (fee : C.encode.length≤(Shore.page A pad).length^3) :
    Coast.Eligible Shore.dom Shore.body Shore.width (Shore.page A pad) C.encode ∧
      Shore.page A pad∈Shore.Q := by
  have valid := NativeSafety.uniformCompactDomain_own A pad
  have good : Coast.Good Shore.body Shore.width (Shore.page A pad) C.encode :=
    fun r _ => (Shore.applies _ _ _).mpr ⟨valid,raw A pad proof read r⟩
  exact ⟨⟨valid,fee,good⟩,(Shore.original _).mpr ⟨valid,_,fee,good⟩⟩

theorem protected_loop :
    ∃ q : (machine loop).toTM.Q → Prop, ∀ pad, Protection (Select.packet loop pad) q := by
  obtain ⟨q,start,no,step⟩ := protection
  exact ⟨q,fun d => ⟨start d,no,step⟩⟩

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.pass
#print axioms CoastlineQ.Own.Bare.accepted
#print axioms CoastlineQ.Own.Bare.protected_loop
