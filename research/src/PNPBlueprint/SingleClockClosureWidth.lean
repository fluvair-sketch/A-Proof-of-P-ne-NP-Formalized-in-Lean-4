import PNPBlueprint.SingleClockClosureLiteralEval

/-! Actual closure-literal width after an original native checkpoint.
The checkpoint's three heads determine the sufficient B, without using
the tape length or prep runtime as a radius. This does not assert a
paid parser, a fast invariant oracle, or bounds for arbitrary row values. -/
namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

private theorem closureStep_headBound {tm : TM 1} {c next : Cfg 1 tm.Q}
    (hs : tm.step c = some next) {B : Nat} (hb : metaAtMost B (viewMeta c)) :
    metaAtMost (B+1) (viewMeta next) := by
  obtain ⟨_,h,_⟩ := exactLocalStep hs rfl
  rw [h]
  have hd (p : Nat) (s : Dir3) : moveIndex p s ≤ p+1 := by
    cases s <;> simp [moveIndex] <;> omega
  rcases hb with ⟨hi,hw,ho⟩
  exact ⟨(hd _ _).trans (by omega),(hd _ _).trans (by omega),(hd _ _).trans (by omega)⟩

theorem closureReach_headBound {tm : TM 1} {c f : Cfg 1 tm.Q} {t : Nat}
    (h : tm.reachesIn t c f) :
    ∀ B : Nat, metaAtMost B (viewMeta c) → metaAtMost (B+t) (viewMeta f) := by
  induction h with
  | zero => intro B hb; simpa using hb
  | @step p mid u q he _ ih =>
    intro B hb
    have h' := ih (B+1) (closureStep_headBound he hb)
    rwa [show B+1+u = B+(u+1) by omega] at h'

noncomputable def nativeExactCheckpointRadius {k : Nat} (D : TM k) (junk : List Bool) : Nat :=
  let d := encodeDesc (nativePackedCompilerTM D).descOfTM
  let bs := (d ++ junk).length.bits
  max (d.length+1) (max (bs.length+1) ((pair d bs).length+1))

theorem nativeExactCheckpointRadius_fits {k : Nat} (D : TM k) (junk : List Bool) :
    metaAtMost (nativeExactCheckpointRadius D junk) (viewMeta (rawCompilerCheckpoint D junk)) := by
  simpa only [metaAtMost,viewMeta,nativeExactCheckpointRadius] using
    (show (rawCompilerCheckpoint D junk).input.head ≤ nativeExactCheckpointRadius D junk ∧
      ((rawCompilerCheckpoint D junk).work 0).head ≤ nativeExactCheckpointRadius D junk ∧
      (rawCompilerCheckpoint D junk).output.head ≤ nativeExactCheckpointRadius D junk from by
        obtain ⟨hi,_,hw,ho⟩ := rawCompiler_checkpoint_heads D junk
        rw [hi,hw,ho]
        unfold nativeExactCheckpointRadius
        exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩)

theorem native_width_nat_fits (raw : TMDesc) (B d u : Nat) (hu : u ≤ B+d) :
    u < 2^(nativeTrialWidth raw B d) :=
  (hu.trans_lt (Nat.lt_size_self _)).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem native_width_state_fits (raw : TMDesc) (B d : Nat) (q : raw.toTM.Q) :
    q.val < 2^(nativeTrialWidth raw B d) ∧ nativeTrialDecodeState raw q.val = some q := by
  have h : (show Fin (2^raw.w+1) from q).val < 2^raw.w+1 :=
    (show Fin (2^raw.w+1) from q).isLt
  refine ⟨?_,?_⟩
  · have hlt : raw.w < nativeTrialWidth raw B d :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    exact (Nat.le_of_lt_succ h).trans_lt (Nat.pow_lt_pow_right (by decide) hlt)
  · simp only [nativeTrialDecodeState,dif_pos h]
    apply congrArg (fun q : raw.toTM.Q => some q)
    exact Fin.ext rfl

private theorem closureRead_prefix (pre suffix : List Bool) (w n : Nat) (hn : n < 2^w) :
    readNatField (pre ++ Nat.toBits w n ++ suffix) pre.length w = n := by
  unfold readNatField
  rw [List.append_assoc, List.drop_left]
  conv => lhs; arg 1; arg 1; rw [← Nat.length_toBits w n]
  rw [List.take_left]
  exact Nat.fromBits_toBits hn

/-- Real native STEP, including a halted successor, round trips all
five recomputed fixed-width fields. Kept address bits and values are
still the literal's original suffix; no repacking or reachability oracle. -/
theorem closure_successor_literal_no_truncation {k : Nat} (raw : TMDesc)
    (input row : List Bool) (B deadline t : Nat)
    (m : Meta raw.toTM.Q) (a : Fin k → Writable)
    (v : Fin k ⊕ Bool → Γ) (entry now next : Cfg 1 raw.toTM.Q)
    (hentry : metaAtMost B (viewMeta entry))
    (reach : raw.toTM.reachesIn t entry now) (active : t < deadline)
    (hdec : decodeTrialBits (nativeTrialWidth raw B deadline)
      (nativeTrialDecodeState raw) row = some (.closure t m a v))
    (step : raw.toTM.step now = some next)
    (hi : now.input.cells = (Tape.init (input.map Γ.ofBool)).cells)
    (hm : m = viewMeta now)
    (hold : ∀ i, v i = viewCell now (extendAddr m a i)) :
    let w := nativeTrialWidth raw B deadline
    let z := closureSuccessorPayload (k:=k) raw input row w t m
    readNatField z 0 w = t+1 ∧
    nativeTrialDecodeState raw (readNatField z w w) = some next.state ∧
    readNatField z (2*w) w = next.input.head ∧
    readNatField z (3*w) w = (next.work 0).head ∧
    readNatField z (4*w) w = next.output.head := by
  dsimp only
  obtain ⟨hn,_⟩ := closureNextRecord_real raw input row B deadline t m a v now next
    hdec step hi hm hold
  have hh := closureStep_headBound step (closureReach_headBound reach B hentry)
  rcases hh with ⟨hhI,hhW,hhO⟩
  let w := nativeTrialWidth raw B deadline
  have ft : t+1 < 2^w := native_width_nat_fits raw B deadline _ (by omega)
  have fi : next.input.head < 2^w := native_width_nat_fits raw B deadline _
    (by change next.input.head ≤ B+t+1 at hhI; omega)
  have fw : (next.work 0).head < 2^w := native_width_nat_fits raw B deadline _
    (by change (next.work 0).head ≤ B+t+1 at hhW; omega)
  have fo : next.output.head < 2^w := native_width_nat_fits raw B deadline _
    (by change next.output.head ≤ B+t+1 at hhO; omega)
  obtain ⟨fs,ds⟩ := native_width_state_fits raw B deadline next.state
  let p (j : Nat) := Nat.toBits w j
  let tail := (row.drop (2+5*w)).take (k*(w+1)) ++
    (List.ofFn fun i : Fin k => initialValueBits
      ((closureNextRecord (k:=k) raw input row w m).2 i).1).flatten
  have ht := closureRead_prefix [] (p next.state.val ++ p next.input.head ++
    p (next.work 0).head ++ p next.output.head ++ tail) w (t+1) ft
  have hs := closureRead_prefix (p (t+1)) (p next.input.head ++ p (next.work 0).head ++
    p next.output.head ++ tail) w next.state.val fs
  have hI := closureRead_prefix (p (t+1) ++ p next.state.val) (p (next.work 0).head ++
    p next.output.head ++ tail) w next.input.head fi
  have hW := closureRead_prefix (p (t+1) ++ p next.state.val ++ p next.input.head)
    (p next.output.head ++ tail) w (next.work 0).head fw
  have hO := closureRead_prefix (p (t+1) ++ p next.state.val ++ p next.input.head ++
    p (next.work 0).head) tail w next.output.head fo
  have h2 : w+w = 2*w := by omega
  have h3 : w+w+w = 3*w := by omega
  have h4 : w+w+w+w = 4*w := by omega
  have hS : nativeTrialDecodeState raw
      (readNatField (p (t+1) ++ p next.state.val ++ p next.input.head ++ p (next.work 0).head ++
        p next.output.head ++ tail) w w) = some next.state := by
    have hS' := congrArg (nativeTrialDecodeState raw) hs
    simpa only [List.append_assoc, p, Nat.length_toBits, ds] using hS'
  unfold closureSuccessorPayload
  dsimp only
  rw [hn]
  simp only [viewMeta]
  simp only [List.append_assoc, List.length_append, p, Nat.length_toBits, List.length_nil,
    List.nil_append, h2,h3,h4, tail] at ht hS hI hW hO ⊢
  have h23 : w+2*w = 3*w := by omega
  have h34 : w+3*w = 4*w := by omega
  simp only [h23,h34] at hW hO
  exact ⟨ht,hS,hI,hW,hO⟩

#print axioms closure_successor_literal_no_truncation
#print axioms nativeExactCheckpointRadius_fits
end PNPBlueprint.FixedAlternation.NativeSafety