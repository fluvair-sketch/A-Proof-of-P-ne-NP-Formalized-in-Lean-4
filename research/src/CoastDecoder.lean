import CoastTrace
import Complexitylib.Models.TuringMachine.UTM.Internal.Interp

/-! Native trial fields on the actual pinned code of the 2026 archive. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode

/- Source: SingleClockActualCheckpointInit.lean, lines 29–56
   Original bodies, local namespace. -/
def initialAddr (width : Nat) (row : List Bool) {k : Nat} (i : Fin k) : Writable :=
  let q := 2+5*width + i.val*(width+1)
  let a := readNatField row (q+1) width
  if row[q]?.getD false then .out a else .work a

/-- Exactly the original tagged decoder's address map on an INIT result:
time, old value and writable heads in the raw trial are not trusted. -/
theorem decoded_initial_addr {k w : Nat} {Q : Type}
    (state : Nat → Option Q) (row : List Bool) (a : Fin k → Writable)
    (hr : decodeTrialBits w state row = some (.initial a)) :
    a = initialAddr w row := by
  unfold decodeTrialBits at hr
  split at hr
  · simp at hr
  · dsimp only at hr
    split at hr
    all_goals try simp at hr
    all_goals
      first
      | exact hr.symm
      | cases hs : state (readNatField row (2+w) w) <;>
          simp [hs,Option.bind] at hr

def initialValueBits : Γ → List Bool
  | .zero => [false,false]
  | .one => [false,true]
  | .blank => [true,false]
  | .start => [true,true]

/- Source: SingleClockActualClosureStep.lean, lines 10–47
   Original bodies, local namespace. -/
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

/- Source: SingleClockClosureKeepLoop.lean, lines 15–25
   Original bodies, local namespace. -/
def keepAddressBits (w : Nat) : Writable → List Bool
  | .work h => false :: Nat.toBits w h
  | .out h => true :: Nat.toBits w h

def keepKnownHeader (w : Nat) (row : List Bool) := (row.drop 2).take (5*w)

def keepTypedQuery {k : Nat} (w : Nat) (head : List Bool)
    (a : Fin k → Writable) (v : Fin k → Γ) : List Bool :=
  head ++ (List.ofFn fun i => keepAddressBits w (a i)).flatten ++
    (List.ofFn fun i => initialValueBits (v i)).flatten


/- Source: SingleClockClosureCodeInvariant.lean, lines 9–15
   Original bodies, local namespace. -/
def typedInvHeader (raw : TMDesc) (w t : Nat) (m : Meta raw.toTM.Q) : List Bool :=
  Nat.toBits w t ++ Nat.toBits w m.state.val ++ Nat.toBits w m.inputHead ++
    Nat.toBits w m.workHead ++ Nat.toBits w m.outHead

def invariantOfCode {k : Nat} (raw : TMDesc) (w : Nat) (code : RawCircuit) :
    BoolInv k raw.toTM.Q :=
  fun t m a v => (code.eval? (keepTypedQuery w (typedInvHeader raw w t m) a v)).getD false


theorem forbid_fields {k w : Nat} {Q : Type}
    (state : Nat → Option Q) (row : List Bool) (t : Nat) (m : Meta Q)
    (a : Fin k → Writable) (v : Fin k → Γ)
    (hr : decodeTrialBits w state row = some (.forbid t m a v)) :
    t = readNatField row 2 w ∧
    m.inputHead = readNatField row (2+2*w) w ∧
    m.workHead = readNatField row (2+3*w) w ∧
    m.outHead = readNatField row (2+4*w) w ∧ a=initialAddr w row := by
  unfold decodeTrialBits at hr
  split at hr
  · simp at hr
  dsimp only at hr
  split at hr
  all_goals try simp at hr
  all_goals cases hs : state (readNatField row (2+w) w) <;> simp [hs,Option.bind] at hr
  rcases hr with ⟨ht,hm,ha,hv⟩
  subst t;subst m;subst a
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/- Source: SingleClockActualTraceSupply.lean, lines 140–162
   Original bodies, local namespace. -/
private theorem traceFieldFit (row : List Bool) (o w : Nat) :
    readNatField row o w < 2^w := by
  unfold readNatField
  exact (Nat.fromBits_lt_pow_length _).trans_le
    (Nat.pow_le_pow_right (by decide) (by simp [List.length_take]))

private theorem initialAddrFits {k : Nat} (w : Nat) (row : List Bool) (i : Fin k) :
    addressAtMost (2^w-1) (initialAddr w row i) := by
  unfold initialAddr
  dsimp only
  split <;> exact Nat.le_sub_one_of_lt (traceFieldFit _ _ _)

private theorem oldAddrFits {k : Nat} {Q : Type} (w : Nat) (m : Meta Q)
    (a : Fin k → Writable)
    (hw : m.workHead < 2^w) (ho : m.outHead < 2^w)
    (ha : ∀ i, addressAtMost (2^w-1) (a i)) (j : Fin k ⊕ Bool) :
    addressAtMost (2^w-1) (extendAddr m a j) := by
  cases j with
  | inl i => exact ha i
  | inr b => cases b
             · exact Nat.le_sub_one_of_lt hw
             · exact Nat.le_sub_one_of_lt ho


/- Source: SingleClockActualTraceSupply.lean, lines 183–262
   Proof adapted to the local extraction of the same FORBID fields. -/
/-- A trace reader agreeing only on representable typed data is enough.
Any true closure antecedent forces a real predecessor, bounding the
successor fields by the physical native head radius. Arbitrary fake
counterfactual rows are allowed and need not satisfy that stronger radius. -/
theorem indexedTrace_all_raw_tests {k : Nat} (tm : TM 1) (c f : Cfg 1 tm.Q)
    (B d T w : Nat) (state : Nat → Option tm.Q) (A : BoolInv k tm.Q)
    (hk : 0 < k) (hB : metaAtMost B (viewMeta c)) (hW : B+d < 2^w)
    (hr : tm.reachesIn T c f) (hh : tm.halted f)
    (rejects : f.output.cells 1 ≠ Γ.one)
    (exactReader : ∀ t m a v, NativeFits w t m a →
      (A t m a v = true ↔ ActualTraceInv tm c t m a v)) :
    ∀ row, testTrialBits tm c d w state A row = true := by
  classical
  intro row
  unfold testTrialBits
  cases hdec : decodeTrialBits (k:=k) w state row with
  | none => rfl
  | some r =>
    cases r with
    | initial a =>
      simp only [testTrial]
      split
      · have ha := decoded_initial_addr state row a hdec
        obtain ⟨h1,h2,h3⟩ := hB
        apply (exactReader _ _ _ _ ⟨by omega,by omega,by omega,by omega,?_⟩).mpr
        · exact ⟨c,rfl,rfl,fun _ => rfl⟩
        · intro i
          rw [ha]
          exact initialAddrFits _ _ _
      · rfl
    | closure t m a v =>
      obtain ⟨ht0,_,h1,h2,h3,ha,hv0⟩ := closure_decoded_original_fields state row t m a v hdec
      have Ft : t < 2^w := by rw [ht0]; exact traceFieldFit _ _ _
      have F1 : m.inputHead < 2^w := by rw [h1]; exact traceFieldFit _ _ _
      have F2 : m.workHead < 2^w := by rw [h2]; exact traceFieldFit _ _ _
      have F3 : m.outHead < 2^w := by rw [h3]; exact traceFieldFit _ _ _
      have Fa (i : Fin k) : addressAtMost (2^w-1) (a i) := by rw [ha]; exact initialAddrFits w row i
      simp only [testTrial]
      try dsimp only
      split
      · next hg =>
        rcases hg with ⟨ht,hs,hda,hv⟩
        split
        · next hAll =>
          have inject := (distinctB_correct _).mp hda
          have held (g : Fin k → Fin k ⊕ Bool) (hsort : StrictMono (fun i => rowIndex (g i)))
              (hinj : Function.Injective (fun i => extendAddr m a (g i))) :
              ActualTraceInv tm c t m (fun i => extendAddr m a (g i)) (fun i => v (g i)) := by
            apply (exactReader _ _ _ _ ⟨Ft,F1,F2,F3,fun i => oldAddrFits w m a F2 F3 Fa (g i)⟩).mp
            obtain ⟨O,ho,hgo⟩ := all_mono_selectors_covered g hsort
            subst g
            have htested := (testAllKeep_iff _).mp hAll O ho
            simpa only [if_pos ((distinctB_correct _).mpr hinj)] using htested
          have hn := actualTraceAdvance tm c d hk t ht m a v hs inject ((consistentB_correct _ _).mp hv) held
          have hn' := hn
          obtain ⟨q,hq,hmeta,_⟩ := hn'
          obtain ⟨hq1,hq2,hq3⟩ := probeExactRadius hq hB
          have hwNext : NativeFits w (t+1) (nextMeta tm c.input.cells m (v (.inr false)) (v (.inr true))) a := by
            rw [hmeta]
            exact ⟨by omega,by omega,by omega,by omega,Fa⟩
          exact (exactReader _ _ _ _ hwNext).mpr hn
        · rfl
      · rfl
    | forbid t m a v =>
      obtain ⟨ht0,h1,h2,h3,ha⟩ := forbid_fields state row t m a v hdec
      have hFit : NativeFits w t m a := by
        rw [ht0]
        refine ⟨traceFieldFit _ _ _,by rw [h1]; exact traceFieldFit _ _ _,by rw [h2]; exact traceFieldFit _ _ _,
          by rw [h3]; exact traceFieldFit _ _ _,fun i => by rw [ha]; exact initialAddrFits w row i⟩
      simp only [testTrial]
      split
      · next hg =>
        rcases hg with ⟨ht,hm,hdist,hDanger⟩
        cases hA : A t m a v
        · rfl
        · exact False.elim (actualTraceRejectsHaltOne tm c f d T hr hh rejects t ht m hm a v
            ((distinctB_correct _).mp hdist) ((dangerB_correct _ _).mp hDanger)
            ((exactReader _ _ _ _ hFit).mp hA))
      · rfl

end KnotRoundTrip.Next.Coast.Native
