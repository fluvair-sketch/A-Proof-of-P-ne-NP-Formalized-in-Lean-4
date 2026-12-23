import PNPBlueprint.SingleClockActualClosureStep

/-! Following d2d159b and 7f6a7de. The active literal .closure response
uses the one genuine old tagged row, exact computed next state/time/heads,
original address fields and new values. Ordinary original guards and
testAllKeep must pass; boolean invariant realization of the retained
circuit is an explicit premise. Packed fixed-width fields can truncate
without a separate bound, so no unconditional circuit realization is
asserted. FP construction, paid retained-subset loop, width representability
and full raw dispatcher remain open. Pinned 7960 exact dependency bodies
streamed through lean --stdin; exit0 with no sorryAx, no cache writes. -/

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

/-- Actual successor literal consumed by the same invariant circuit: original
address bits copied verbatim, and newly computed native meta/symbols written
once. Write-mask is a physical side condition, not an extra circuit port. -/
def closureSuccessorPayload {k : Nat} (raw : TMDesc)
    (input row : List Bool) (w t : Nat) (m : Meta raw.toTM.Q) : List Bool :=
  let next := closureNextRecord (k:=k) raw input row w m
  Nat.toBits w (t+1) ++ Nat.toBits w next.1.state.val ++
    Nat.toBits w next.1.inputHead ++ Nat.toBits w next.1.workHead ++ Nat.toBits w next.1.outHead ++
    (row.drop (2+5*w)).take (k*(w+1)) ++
    (List.ofFn fun i : Fin k => initialValueBits (next.2 i).1).flatten

def keepsByOriginal {Q : Type} {k : Nat} (A : BoolInv k Q)
    (t : Nat) (m : Meta Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ) : Bool :=
  testAllKeep fun f =>
    let a' := fun i => extendAddr m a (f i)
    if distinctB a' then A t m a' (fun i => v (f i)) else true

/-- One identical original challenge, including aliases. The guard still
skips non-injective or inconsistent trials. The real .closure successor
circuit can be used here, conditional on its invariant realization and
successful actual eval. Old subset checks are not silently bypassed. -/
theorem closure_literal_eval {k : Nat} (raw : TMDesc)
    (init : Cfg 1 raw.toTM.Q) (input row : List Bool) (w d t : Nat)
    (m : Meta raw.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (A : BoolInv k raw.toTM.Q) (code : RawCircuit) (b : Bool)
    (hinput : init.input.cells = (Tape.init (input.map Γ.ofBool)).cells)
    (hr : decodeTrialBits w (nativeTrialDecodeState raw) row = some (.closure t m a v))
    (run : code.eval? (closureSuccessorPayload (k:=k) raw input row w t m) = some b)
    (realizes : let next := closureNextRecord (k:=k) raw input row w m
      b = A (t+1) next.1 a (fun i => (next.2 i).1))
    (hGuard : t<d ∧ m.state ≠ raw.toTM.qhalt ∧ distinctB a ∧ consistentB (extendAddr m a) v)
    (hKeep : keepsByOriginal A t m a v = true) :
    testTrialBits raw.toTM init d w (nativeTrialDecodeState raw) A row =
      (code.eval? (closureSuccessorPayload (k:=k) raw input row w t m)).getD false := by
  classical
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ hr, run]
  obtain ⟨_,_,_,_,_,ha,hv⟩ := closure_decoded_original_fields _ row t m a v hr
  have hb : b = A (t+1)
      (nextMeta raw.toTM init.input.cells m (v (.inr false)) (v (.inr true))) a
      (fun i => nextCell raw.toTM init.input.cells m (v (.inr false)) (v (.inr true)) (a i) (v (.inl i))) := by
    simpa only [closureNextRecord, ← hinput, ← ha, ← hv] using realizes
  simp [keepsByOriginal] at hKeep
  simp [testTrial,hGuard.1,hGuard.2.1,hGuard.2.2.1,hGuard.2.2.2,hKeep,hb]

/-- A genuinely realized old packet always passes its alias check (even
when an original kept address also names a genuine head cell). -/
theorem closure_consistent_actual {k : Nat} (raw : TMDesc) (now : Cfg 1 raw.toTM.Q)
    (m : Meta raw.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hv : ∀ i, v i = viewCell now (extendAddr m a i)) :
    consistentB (extendAddr m a) v = true := by
  apply (consistentB_correct _ _).mpr
  intro i j h
  rw [hv i,hv j,h]

#print axioms closure_literal_eval
#print axioms closure_consistent_actual
end PNPBlueprint.FixedAlternation.NativeSafety