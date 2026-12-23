import PNPBlueprint.SingleClockClosureWidth
/-! Exact existing STEP keep loop, not just a supplied summary bit.
There are (k+2)^2 original index-pair visits, with only p<q and injective
keeps calling the circuit, plus at most one actual successor call. Each
query comprises 5w old header bits and k original (w+1)-bit addresses
plus k two-bit original symbols. A straightforward schedule charges
k scans of the O(k(w+1)+w) trial row to gather one keep, plus pairwise
O(k²) width-w comparisons, and one actual circuit evaluation. Re-scan
overhead and unary-w/explicit code/projection supply must still be paid.
This is the Boolean schedule, not a verified FP implementation or a
realization of the proof-circuit premise. -/
namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

def keepAddressBits (w : Nat) : Writable → List Bool
  | .work h => false :: Nat.toBits w h
  | .out h => true :: Nat.toBits w h

def keepKnownHeader (w : Nat) (row : List Bool) := (row.drop 2).take (5*w)

def keepTypedQuery {k : Nat} (w : Nat) (head : List Bool)
    (a : Fin k → Writable) (v : Fin k → Γ) : List Bool :=
  head ++ (List.ofFn fun i => keepAddressBits w (a i)).flatten ++
    (List.ofFn fun i => initialValueBits (v i)).flatten

/-- Exact real old closure slots. The two extra slots are defined by
actual original work/output head fields, not padding or invented addresses. -/
def keepOldAddr (w : Nat) (row : List Bool) {k : Nat} : Fin k ⊕ Bool → Writable
  | .inl i => initialAddr w row i
  | .inr false => .work (readNatField row (2+3*w) w)
  | .inr true => .out (readNatField row (2+4*w) w)

def keepRawQuery {k : Nat} (w : Nat) (row : List Bool) (f : Fin k → Fin k ⊕ Bool) :=
  keepTypedQuery w (keepKnownHeader w row)
    (fun i => keepOldAddr w row (f i)) (fun i => closureOldAddressed w row (f i))

def keepsByRawCircuit {k : Nat} (w : Nat) (row : List Bool) (code : RawCircuit) : Bool :=
  testAllKeep (k:=k) fun f =>
    if distinctB (fun i => keepOldAddr w row (f i))
    then (code.eval? (keepRawQuery w row f)).getD false else true

theorem keepOldAddr_exact {k : Nat} (raw : TMDesc) (w t : Nat)
    (row : List Bool) (m : Meta raw.toTM.Q) (a : Fin k → Writable)
    (v : Fin k ⊕ Bool → Γ)
    (hdec : decodeTrialBits w (nativeTrialDecodeState raw) row = some (.closure t m a v)) :
    (keepOldAddr w row : Fin k ⊕ Bool → Writable) = extendAddr m a ∧
    (closureOldAddressed w row : Fin k ⊕ Bool → Γ) = v := by
  obtain ⟨_,_,_,hw,ho,ha,hv⟩ := closure_decoded_original_fields _ row t m a v hdec
  refine ⟨?_,hv.symm⟩
  funext j
  cases j with
  | inl i => rw [ha]; rfl
  | inr b => cases b <;> simp [keepOldAddr,extendAddr,hw,ho]

theorem keepsRaw_exact {k : Nat} (raw : TMDesc) (w t : Nat) (row : List Bool)
    (m : Meta raw.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (A : BoolInv k raw.toTM.Q) (code : RawCircuit)
    (hdec : decodeTrialBits w (nativeTrialDecodeState raw) row = some (.closure t m a v))
    (contract : ∀ a' v', Function.Injective a' →
      (code.eval? (keepTypedQuery w (keepKnownHeader w row) a' v')).getD false =
        A t m a' v') :
    keepsByRawCircuit (k:=k) w row code = keepsByOriginal A t m a v := by
  obtain ⟨ha,hv⟩ := keepOldAddr_exact raw w t row m a v hdec
  unfold keepsByRawCircuit keepsByOriginal
  congr 1
  funext f
  simp only [keepRawQuery,ha,hv]
  split
  · rename_i h
    exact contract _ _ ((distinctB_correct _).mp h)
  · rfl

/-- Own output convention: none (invalid code or wrong arity) is false.
As in original STEP, a malformed/irrelevant old trial does not veto. -/
def closureGuardedRawCircuit {k : Nat} (raw : TMDesc) (input row : List Bool)
    (w deadline t : Nat) (m : Meta raw.toTM.Q) (code : RawCircuit) : Bool :=
  if t < deadline ∧ m.state ≠ raw.toTM.qhalt ∧
      distinctB (initialAddr (k:=k) w row) ∧
      consistentB (keepOldAddr (k:=k) w row) (closureOldAddressed (k:=k) w row)
  then if keepsByRawCircuit (k:=k) w row code
    then (code.eval? (closureSuccessorPayload (k:=k) raw input row w t m)).getD false
    else true
  else true

/-- Full original closure branch: every retained subset and then the
genuine successor are called on one real code. It is essential that
this still states the code's realization premise. -/
theorem closureGuardedRaw_exact {k : Nat} (raw : TMDesc)
    (init : Cfg 1 raw.toTM.Q) (input row : List Bool) (w d t : Nat)
    (m : Meta raw.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (A : BoolInv k raw.toTM.Q) (code : RawCircuit)
    (hinput : init.input.cells = (Tape.init (input.map Γ.ofBool)).cells)
    (hdec : decodeTrialBits w (nativeTrialDecodeState raw) row = some (.closure t m a v))
    (keeps : ∀ a' v', Function.Injective a' →
      (code.eval? (keepTypedQuery w (keepKnownHeader w row) a' v')).getD false =
        A t m a' v')
    (next : let recd := closureNextRecord (k:=k) raw input row w m
      (code.eval? (closureSuccessorPayload (k:=k) raw input row w t m)).getD false =
        A (t+1) recd.1 a (fun i => (recd.2 i).1)) :
    closureGuardedRawCircuit (k:=k) raw input row w d t m code =
      testTrialBits raw.toTM init d w (nativeTrialDecodeState raw) A row := by
  classical
  have hkeep := keepsRaw_exact raw w t row m a v A code hdec keeps
  obtain ⟨he,hv⟩ := keepOldAddr_exact raw w t row m a v hdec
  obtain ⟨_,_,_,_,_,ha,hv'⟩ := closure_decoded_original_fields _ row t m a v hdec
  unfold closureGuardedRawCircuit
  rw [hkeep,he,hv,←ha,testTrialBits_valid _ _ _ _ _ _ _ _ hdec]
  have hnext :
      (code.eval? (closureSuccessorPayload (k:=k) raw input row w t m)).getD false =
      A (t+1) (nextMeta raw.toTM init.input.cells m (v (.inr false)) (v (.inr true))) a
        (fun i => nextCell raw.toTM init.input.cells m (v (.inr false)) (v (.inr true)) (a i) (v (.inl i))) := by
    simpa only [closureNextRecord, ← hinput, ← ha, ← hv'] using next
  simp [testTrial,keepsByOriginal,hnext]

#print axioms keepsRaw_exact
#print axioms closureGuardedRaw_exact
end PNPBlueprint.FixedAlternation.NativeSafety