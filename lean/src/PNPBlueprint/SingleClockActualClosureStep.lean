import PNPBlueprint.SingleClockActualCheckpointInit

/-! Real STEP successor from the original decoded raw closure on one native
descriptor and the unchanged original input. The bounded subset loop is
not implemented and no polytime outer parser is charged here. -/

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

def closureOldSymbol (row : List Bool) (off : Nat) : Γ :=
  match readNatField row off 2 with
  | 0 => .zero
  | 1 => .one
  | 2 => .blank
  | _ => .start

def closureOldAddressed (w : Nat) (row : List Bool) {k : Nat}
    (i : Fin k ⊕ Bool) : Γ :=
  closureOldSymbol row (2+5*w+k*(w+1)+2*rowIndex i)

/-- All encoded fields come from the same real row, including both old
writable-head reads in their two original trailing slots. -/
theorem closure_decoded_original_fields {k w : Nat} {Q : Type}
    (state : Nat → Option Q) (row : List Bool) (t : Nat) (m : Meta Q)
    (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hr : decodeTrialBits w state row = some (.closure t m a v)) :
    t = readNatField row 2 w ∧
    state (readNatField row (2+w) w) = some m.state ∧
    m.inputHead = readNatField row (2+2*w) w ∧
    m.workHead = readNatField row (2+3*w) w ∧
    m.outHead = readNatField row (2+4*w) w ∧
    a = initialAddr w row ∧ v = closureOldAddressed w row := by
  unfold decodeTrialBits at hr
  split at hr
  · simp at hr
  · dsimp only at hr
    split at hr
    all_goals try simp at hr
    all_goals
      cases hs : state (readNatField row (2+w) w) <;>
        simp [hs,Option.bind] at hr
    rcases hr with ⟨ht,hm,ha,hv⟩
    subst t
    subst m
    subst a
    subst v
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def closureWriteMask {Q : Type} (m : Meta Q) : Writable → Bool
  | .work p => decide (m.workHead ≠ 0 ∧ p = m.workHead)
  | .out p => decide (m.outHead ≠ 0 ∧ p = m.outHead)

/-- Write enable uses physical addressing/marker semantics, never comparison
of old and new values. The readonly input is the actual original word. -/
def closureNextRecord {k : Nat} (raw : TMDesc) (input row : List Bool)
    (w : Nat) (m : Meta raw.toTM.Q) : Meta raw.toTM.Q × (Fin k → Γ × Bool) :=
  let v : Fin k ⊕ Bool → Γ := closureOldAddressed w row
  let I := (Tape.init (input.map Γ.ofBool)).cells
  let wr := v (.inr false)
  let or := v (.inr true)
  (nextMeta raw.toTM I m wr or,
    fun i => (nextCell raw.toTM I m wr or (initialAddr (k:=k) w row i) (v (.inl i)),
      closureWriteMask m (initialAddr (k:=k) w row i)))

theorem closureNextRecord_real {k : Nat} (raw : TMDesc) (input row : List Bool)
    (B deadline t : Nat) (m : Meta raw.toTM.Q) (a : Fin k → Writable)
    (v : Fin k ⊕ Bool → Γ) (now next : Cfg 1 raw.toTM.Q)
    (hdec : decodeTrialBits (nativeTrialWidth raw B deadline)
      (nativeTrialDecodeState raw) row = some (.closure t m a v))
    (step : raw.toTM.step now = some next)
    (hi : now.input.cells = (Tape.init (input.map Γ.ofBool)).cells)
    (hm : m = viewMeta now)
    (hold : ∀ i, v i = viewCell now (extendAddr m a i)) :
    let record := closureNextRecord (k:=k) raw input row (nativeTrialWidth raw B deadline) m
    record.1 = viewMeta next ∧
      ∀ i, (record.2 i).1 = viewCell next (a i) ∧
        (record.2 i).2 = closureWriteMask (viewMeta now) (a i) := by
  dsimp only
  obtain ⟨_,_,_,_,_,ha,hv⟩ := closure_decoded_original_fields _ row t m a v hdec
  have W : closureOldAddressed (nativeTrialWidth raw B deadline) row (.inr false : Fin k ⊕ Bool) =
      viewCell now (.work (now.work 0).head) := by
    rw [←hv,hold]
    simp [extendAddr,hm,viewMeta]
  have O : closureOldAddressed (nativeTrialWidth raw B deadline) row (.inr true : Fin k ⊕ Bool) =
      viewCell now (.out now.output.head) := by
    rw [←hv,hold]
    simp [extendAddr,hm,viewMeta]
  obtain ⟨_,nh,nc⟩ := exactLocalStep step hi
  simp only [closureNextRecord,W,O,hm,←ha]
  refine ⟨nh.symm,?_⟩
  intro i
  refine ⟨?_,trivial⟩
  have E : closureOldAddressed (nativeTrialWidth raw B deadline) row (.inl i) =
      viewCell now (a i) := by rw [←hv,hold]; rfl
  rw [E]
  exact (nc (a i)).symm

/-- An unchanged write still pays the corresponding physical event. -/
theorem closure_mask_same_value {Q : Type} (m : Meta Q) (i : Nat)
    (h : m.workHead ≠ 0) (atHead : i = m.workHead)
    (old new : Γ) (_same : new = old) :
    closureWriteMask m (.work i) = true := by
  simp [closureWriteMask,h,atHead]

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.closureNextRecord_real
