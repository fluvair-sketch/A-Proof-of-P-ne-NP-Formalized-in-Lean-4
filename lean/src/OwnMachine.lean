import OwnMachineLift

/-! Transport to the original compiler description.  Its unused numeric
states (including the extra sentinel) never witness validity. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open scoped Classical
noncomputable section

namespace Control
variable (M : TM 1)

/-- Exactly the state map of [TM.descCfg]. -/
def code (q : M.Q) : M.descOfTM.toTM.Q :=
  ⟨(M.stateEquiv q).val, Nat.lt_succ_of_lt
    (lt_of_lt_of_le (M.stateEquiv q).isLt (Nat.le_of_lt Nat.lt_two_pow_self))⟩

private theorem checkedDirection {x : Γ} {d : Dir3} (h : x=Γ.start → d=Dir3.right) :
    (if x=Γ.start then Dir3.right else d)=d := by
  split
  · exact (h ‹_›).symm
  rfl

/-- Even at a marker the interpreted directions are the original
directions, by the three right-of-start clauses of the source table. -/
theorem query (q : M.Q) (i w o : Γ) :
    let d := M.δ q i (fun _ => w) o
    M.descOfTM.toTM.δ (code M q) i (fun _ => w) o = (code M d.1,d.2) := by
  have a := M.descOfTM_lookup (M.stateEquiv q) i w o
  rw [descAct,Equiv.symm_apply_apply] at a
  obtain ⟨hi,hw,ho⟩ := M.δ_right_of_start q i (fun _ => w) o
  dsimp only [TMDesc.toTM,code]
  simp only [a]
  refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · exact Nat.min_eq_left ((M.stateEquiv _).isLt.le.trans (Nat.le_of_lt Nat.lt_two_pow_self))
  · funext j
    rw [Subsingleton.elim j 0]
  · exact checkedDirection hi
  · funext j
    rw [Subsingleton.elim j 0]
    exact checkedDirection (hw 0)
  · exact checkedDirection ho

def dense : Lift M M.descOfTM.toTM where
  f := code M
  inj := by
    intro p q e
    have v := congrArg (fun r : M.descOfTM.toTM.Q => r.val) e
    exact M.stateEquiv.injective (Fin.ext v)
  halt := by
    apply Fin.ext
    exact (Nat.min_eq_left ((M.stateEquiv M.qhalt).isLt.le.trans
      (Nat.le_of_lt Nat.lt_two_pow_self))).symm
  extra _ := False
  apart := fun h => h.elim
  row := fun q i w o _ => query M q i w o

variable {j : ℕ} (A : TM j)

def decision : Zones (packetDecisionTM A) :=
  (ordinary (packedPacketReplayTM A) _).push (verdict j)

def tail : Zones (fusedSeqTM cleanupReplayTM (packetDecisionTM A)) :=
  (fused cleanupReplayTM _).push (decision A)

def native : Zones (nativePackedCompilerTM A) :=
  (ordinary nativePacketPrepTM _).push (tail A)

theorem decision_law : Law (packetDecisionTM A) (decision A) :=
  ordinary_law (packedPacketReplayTM A) (verdict_law j) (first j)

theorem tail_law : Law (fusedSeqTM cleanupReplayTM (packetDecisionTM A)) (tail A) :=
  fused_law cleanupReplayTM (decision_law A)
    (ordinary_after (packedPacketReplayTM A) (first j) (packedPacketReplayTM A).qstart)

theorem native_law : Law (nativePackedCompilerTM A) (native A) :=
  ordinary_law nativePacketPrepTM (tail_law A)
    ((fused cleanupReplayTM (packetDecisionTM A)).outside (decision A) ⟨_,rfl⟩)

theorem checkpoint (d : TMDesc) (junk : List Bool) :
    Entry (native A) (nativeCompilerCheckpoint A d junk).state :=
  (ordinary nativePacketPrepTM _).outside (tail A) ⟨_,rfl⟩

end Control

variable {j : ℕ} (A : TM j)

def zones : Zones (machine A).toTM :=
  (Control.dense (nativePackedCompilerTM A)).push (Control.native A)

theorem laws : Law (machine A).toTM (zones A) :=
  (Control.dense (nativePackedCompilerTM A)).law (Control.native A)
    (Control.native_law A) (fun _ _ _ _ h => h.elim)

theorem entry (pad : ℕ) :
    Entry (zones A) (rawCompilerCheckpoint A (Shore.suffix pad)).state :=
  (Control.dense (nativePackedCompilerTM A)).inside (Control.native A)
    (Control.checkpoint A (machine A) (Shore.suffix pad))

end
end CoastlineQ.Own
#print axioms CoastlineQ.Own.Control.query
#print axioms CoastlineQ.Own.laws
#print axioms CoastlineQ.Own.entry
