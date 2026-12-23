import CubeThreeModels
import PickUniform

/-! The checked target pair is itself one of the mandatory premises.
Consequently a time-independent deletion of *any* address relation
from a protection changes only the corresponding INIT classes. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant
open Coast.Native Feedback.Native
open scoped Classical
noncomputable section
variable {P : Packet} {C : RawCircuit} {Q : P.D.toTM.Q → Prop} {A : Addr → Prop}

def realizes (P : Packet) (C : RawCircuit) (Q : P.D.toTM.Q → Prop) (A : Addr → Prop) :=
  ∀ t m a v, inv P C t m a v=true ↔ Q m.state ∧ ¬A a

def dropped (P : Packet) (A : Addr → Prop) (r : W) :=
  ∃ a : Addr, Wide.names P a r ∧ distinctB a=true ∧ A a

theorem criterion (safe : Bare.Protection P Q) (test : realizes P C Q A) (r : W) :
    (¬clears P.D P.w P.d P.cfg P.state C r) ↔ dropped P A r := by
  change (¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P C) r=true) ↔ _
  rw [testTrialBits,dropped]
  unfold Wide.names
  cases d : decodeTrialBits (k:=2) P.w P.state r with
  | none => simp
  | some item =>
    cases item with
    | initial a =>
      simp only [testTrial,Option.some.injEq,Trial.initial.injEq,exists_eq_left']
      by_cases ok : distinctB a=true
      · rw [ite_eq_left ok,test]
        have start : Q (viewMeta P.cfg).state := safe.init
        simp only [start,ok,true_and,not_not]
      simp [ok]
    | closure t m a v =>
      have yes : testTrial P.D.toTM P.cfg P.d (inv P C) (.closure t m a v)=true := by
        apply (Stop.transition ..).mpr
        intro act prior
        have old := NativeJoin.prior_at prior Sum.inl (fun _ _ e => e)
          ((distinctB_correct _).mp act.2.2.1)
        have fact := (test _ _ _ _).mp old
        exact (test _ _ _ _).mpr ⟨safe.step _ _ _ _ fact.1,fact.2⟩
      exact iff_of_false (not_not.mpr yes) (by simp)
    | forbid t m a v =>
      have yes : testTrial P.D.toTM P.cfg P.d (inv P C) (.forbid t m a v)=true := by
        simp only [testTrial]
        split
        · rename_i act
          have no : inv P C t m a v≠true :=
            fun yes => safe.no (act.2.1 ▸ ((test _ _ _ _).mp yes).1)
          rw [Bool.eq_false_iff.mpr no];rfl
        rfl
      exact iff_of_false (not_not.mpr yes) (by simp)

theorem spelling (P : Packet) (i : Wide.Index P.w) :
    dropped P A (Wide.row i) ↔ A (Wide.target i) := by
  refine ⟨?_,fun a => ⟨_,Wide.encoded P i,(Wide.legal i).1,a⟩⟩
  rintro ⟨y,h,_,z⟩
  have eq := Trial.initial.inj (Option.some.inj (h.symm.trans (Wide.encoded P i)))
  exact eq ▸ z

end
end KnotRoundTrip.Next.Saturation.Mask
