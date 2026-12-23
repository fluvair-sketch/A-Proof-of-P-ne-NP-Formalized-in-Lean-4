import PNPBlueprint.SingleClockQuietActualSupply
namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

private theorem genericGuardNextRadius {tm : TM 1} (I : Nat → Γ)
    (m : Meta tm.Q) (vw vo : Γ) (B t : Nat) (h : metaAtMost (B+t) m) :
    metaAtMost (B+(t+1)) (nextMeta tm I m vw vo) := by
  have mv (p : Nat) (dir : Dir3) : moveIndex p dir ≤ p+1 := by
    cases dir <;> simp [moveIndex] <;> omega
  obtain ⟨h1,h2,h3⟩ := h
  unfold metaAtMost nextMeta
  dsimp only
  exact ⟨(mv _ _).trans (by omega),(mv _ _).trans (by omega),(mv _ _).trans (by omega)⟩

private theorem genericFieldFit (row : List Bool) (o w : Nat) :
    Nat.fromBits ((row.drop o).take w) < 2^w := by
  exact (Nat.fromBits_lt_pow_length _).trans_le
    (Nat.pow_le_pow_right (by decide) (by simp [List.length_take]))

private theorem genericInitialAddrFits {k : Nat} (w : Nat) (row : List Bool) (i : Fin k) :
    addressAtMost (2^w-1) (initialAddr w row i) := by
  unfold initialAddr
  dsimp only
  split <;> exact Nat.le_sub_one_of_lt (genericFieldFit _ _ _)

private theorem genericOldAddrFits {k : Nat} {Q : Type} (w : Nat) (m : Meta Q)
    (a : Fin k → Writable)
    (hw : m.workHead < 2^w) (ho : m.outHead < 2^w)
    (ha : ∀ i, addressAtMost (2^w-1) (a i)) (j : Fin k ⊕ Bool) :
    addressAtMost (2^w-1) (extendAddr m a j) := by
  cases j with
  | inl i => exact ha i
  | inr b => cases b
             · exact Nat.le_sub_one_of_lt hw
             · exact Nat.le_sub_one_of_lt ho

theorem anyLocalGuard_all_original_rows {k : Nat} (tm : TM 1) (c : Cfg 1 tm.Q)
    (B d w : Nat) (state : Nat → Option tm.Q) (A : BoolInv k tm.Q) (J : LocalInv k tm.Q)
    (hB : metaAtMost B (viewMeta c)) (hW : B+d < 2^w)
    (hInit : ∀ a, J 0 (viewMeta c) a (fun i => viewCell c (a i)))
    (hStep : LocalAdvance tm c.input.cells d J)
    (hForbid : RejectsHaltOne tm d J)
    (exactReader : ∀ t m a v, NativeFits w t m a →
      (A t m a v = true ↔ metaAtMost (B+t) m ∧ J t m a v)) :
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
        · exact ⟨by simpa using (show metaAtMost B (viewMeta c) from ⟨h1,h2,h3⟩),hInit a⟩
        · intro i
          rw [ha]
          exact genericInitialAddrFits _ _ _
      · rfl
    | closure t m a v =>
      obtain ⟨ht0,_,h1,h2,h3,ha,hv0⟩ := closure_decoded_original_fields state row t m a v hdec
      have Ft : t < 2^w := by rw [ht0]; exact genericFieldFit _ _ _
      have F1 : m.inputHead < 2^w := by rw [h1]; exact genericFieldFit _ _ _
      have F2 : m.workHead < 2^w := by rw [h2]; exact genericFieldFit _ _ _
      have F3 : m.outHead < 2^w := by rw [h3]; exact genericFieldFit _ _ _
      have Fa (i : Fin k) : addressAtMost (2^w-1) (a i) := by rw [ha]; exact genericInitialAddrFits w row i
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
              metaAtMost (B+t) m ∧ J t m (fun i => extendAddr m a (g i)) (fun i => v (g i)) := by
            apply (exactReader _ _ _ _ ⟨Ft,F1,F2,F3,fun i => genericOldAddrFits w m a F2 F3 Fa (g i)⟩).mp
            obtain ⟨O,ho,hgo⟩ := all_mono_selectors_covered g hsort
            subst g
            have htested := (testAllKeep_iff _).mp hAll O ho
            simpa only [if_pos ((distinctB_correct _).mpr hinj)] using htested
          have hn := hStep t ht m a v hs inject ((consistentB_correct _ _).mp hv)
            (fun g sort unique => (held g sort unique).2)
          have oldR := (held Sum.inl (fun _ _ p => p) inject).1
          have newR := genericGuardNextRadius (tm:=tm) c.input.cells m (v (.inr false)) (v (.inr true)) B t oldR
          obtain ⟨hq1,hq2,hq3⟩ := newR
          have hwNext : NativeFits w (t+1) (nextMeta tm c.input.cells m (v (.inr false)) (v (.inr true))) a := by
            exact ⟨by omega,by omega,by omega,by omega,Fa⟩
          exact (exactReader _ _ _ _ hwNext).mpr ⟨⟨hq1,hq2,hq3⟩,hn⟩
        · rfl
      · rfl
    | forbid t m a v =>
      obtain ⟨ht0,_,h1,h2,h3⟩ := forbidHeaderFields state row t m a v hdec
      obtain ⟨ha,_⟩ := forbid_payload_original state row t m a v hdec
      have hFit : NativeFits w t m a := by
        rw [ht0]
        refine ⟨genericFieldFit _ _ _,by rw [h1]; exact genericFieldFit _ _ _,by rw [h2]; exact genericFieldFit _ _ _,
          by rw [h3]; exact genericFieldFit _ _ _,fun i => by rw [ha]; exact genericInitialAddrFits w row i⟩
      simp only [testTrial]
      split
      · next hg =>
        rcases hg with ⟨ht,hm,hdist,hDanger⟩
        cases hA : A t m a v
        · rfl
        · exact False.elim (hForbid t ht m hm a v
            ((distinctB_correct _).mp hdist) ((dangerB_correct _ _).mp hDanger)
            ((exactReader _ _ _ _ hFit).mp hA).2)
      · rfl

#print axioms anyLocalGuard_all_original_rows
/-- One actually paid guard in the unchanged native packet language.
    Its local invariant is not required to be an exact trace or split. -/
def ActualPaidLocalGuardAt {j : Nat} (D : TM j) (k pad : Nat)
    (budget : Polynomial Nat) : Prop :=
  let raw := fixedNativeDesc D
  let desc := encodeDesc raw
  let junk := List.replicate pad false
  let total := (desc ++ junk).length.bits
  let B := compactPacketRadius k desc total
  let w := uniformShortClockWidth raw.w k desc total
  let d := 2 ^ uniformShortClockExp k desc total
  let c := rawCompilerCheckpoint D junk
  ∃ C : RawCircuit,
    C.encode.length ≤ budget.eval (selfPacket (nativePackedCompilerTM D) pad).length ∧
    ∃ J : LocalInv k raw.toTM.Q,
      (∀ a, J 0 (viewMeta c) a (fun i => viewCell c (a i))) ∧
      LocalAdvance raw.toTM c.input.cells d J ∧ RejectsHaltOne raw.toTM d J ∧
      ∀ t m a v, NativeFits w t m a →
        (invariantOfCode (k:=k) raw w C t m a v = true ↔
          metaAtMost (B+t) m ∧ J t m a v)

/-- Neither the length, the code, the machine nor the accepted language is
    changed when submitting the new general semantic guard. -/
theorem actualCompact_of_actualPaidLocalGuard {j : Nat} (D : TM j) (k pad : Nat)
    (budget : Polynomial Nat) (h : ActualPaidLocalGuardAt D k pad budget) :
    selfPacket (nativePackedCompilerTM D) pad ∈ actualCompactQ k budget := by
  unfold ActualPaidLocalGuardAt at h
  dsimp only at h
  obtain ⟨C,hC,J,hI,hS,hF,hReader⟩ := h
  obtain ⟨hf,hp⟩ := actualPhaseCanonical_checks D
  apply (uniformCompactLanguage_faithful D k pad actualMeteredPhaseWord budget hf hp).mpr
  refine ⟨C,hC,?_⟩
  have hB := fixedNativeRadius_heads D k (List.replicate pad false)
  have hW := (uniformShortClock_fits (fixedNativeDesc D).w k (encodeDesc (fixedNativeDesc D))
    (encodeDesc (fixedNativeDesc D)++List.replicate pad false).length.bits).1
  intro row _
  exact anyLocalGuard_all_original_rows _ _ _ _ _ _ _ J hB hW hI hS hF hReader row

theorem noPaidLocalGuardAt_of_ownRun {j : Nat} (D : TM j) (k pad : Nat)
    (budget : Polynomial Nat) (hk : 0 < k)
    (run : PacketRunAt (actualCompactQ k budget) (fun N => (N+1)^2)
      (nativePackedCompilerTM D) pad) :
    ¬ ActualPaidLocalGuardAt D k pad budget :=
  fun guard => actualCompact_no_own_acceptance_of_quadratic D k pad budget hk run
    (actualCompact_of_actualPaidLocalGuard D k pad budget guard)

/-- A single genuine run agreeing with Q on its own packet suffices;
    global correctness of the source is one way to obtain it, not a premise
    of this contradiction. -/
def SelectedActualPaidLocalGuard (k : Nat) (budget : Polynomial Nat) : Prop :=
  actualCompactQ k budget ∈ P →
    ∃ (j : Nat) (D : TM j) (pad : Nat),
      PacketRunAt (actualCompactQ k budget) (fun N => (N+1)^2)
        (nativePackedCompilerTM D) pad ∧ ActualPaidLocalGuardAt D k pad budget

theorem actualCompact_diagonal_paidLocalGuard (k : Nat) (hk : 0 < k)
    (budget : Polynomial Nat) (h : SelectedActualPaidLocalGuard k budget) : P ≠ NP := by
  intro he
  have hP : actualCompactQ k budget ∈ P :=
    compact_SigmaP_two_in_P_under_collapse he (actualUniformCompactLanguage_SigmaP_two k budget)
  obtain ⟨_,D,pad,run,guard⟩ := h hP
  exact noPaidLocalGuardAt_of_ownRun D k pad budget hk run guard

/-- Only the positive implication at this one literal own packet is
    necessary (when a paid guard actually exists, the reverse is automatic). -/
def OwnPositiveAgreementAt (Q : Language) (g : Nat → Nat) (M : TM 1)
    (pad : Nat) : Prop :=
  let x := selfPadded M pad
  ∃ t : Nat, ∃ c : Cfg 1 M.Q,
    t ≤ g x.length ∧ M.reachesIn t (M.initCfg x) c ∧ M.halted c ∧
      (selfPacket M pad ∈ Q → c.output.cells 1 = Γ.one)

theorem noPaidLocalGuardAt_of_positiveAgreement {j : Nat} (D : TM j) (k pad : Nat)
    (budget : Polynomial Nat) (hk : 0 < k)
    (run : OwnPositiveAgreementAt (actualCompactQ k budget) (fun n => (n+1)^2)
      (nativePackedCompilerTM D) pad) :
    ¬ ActualPaidLocalGuardAt D k pad budget := by
  intro guard
  have yes := actualCompact_of_actualPaidLocalGuard D k pad budget guard
  obtain ⟨t,c,ht,hr,hh,hpositive⟩ := run
  exact noPaidLocalGuardAt_of_ownRun D k pad budget hk
    ⟨t,c,ht,hr,hh,hpositive,fun _ => yes⟩ guard

def SelectedOneSidedActualGuard (k : Nat) (budget : Polynomial Nat) : Prop :=
  actualCompactQ k budget ∈ P →
    ∃ (j : Nat) (D : TM j) (pad : Nat),
      OwnPositiveAgreementAt (actualCompactQ k budget) (fun n => (n+1)^2)
        (nativePackedCompilerTM D) pad ∧ ActualPaidLocalGuardAt D k pad budget

theorem selectedOneSidedActualGuard_iff (k : Nat) (hk : 0 < k)
    (budget : Polynomial Nat) :
    SelectedOneSidedActualGuard k budget ↔ actualCompactQ k budget ∉ P := by
  constructor
  · intro selected yes
    obtain ⟨_,D,pad,hRun,hGuard⟩ := selected yes
    exact noPaidLocalGuardAt_of_positiveAgreement D k pad budget hk hRun hGuard
  · intro no yes
    exact (no yes).elim

theorem actualCompact_diagonal_oneSidedPaidLocalGuard (k : Nat) (hk : 0 < k)
    (budget : Polynomial Nat) (h : SelectedOneSidedActualGuard k budget) : P ≠ NP := by
  intro he
  exact (selectedOneSidedActualGuard_iff k hk budget).mp h
    (compact_SigmaP_two_in_P_under_collapse he (actualUniformCompactLanguage_SigmaP_two k budget))

#print axioms noPaidLocalGuardAt_of_positiveAgreement
#print axioms selectedOneSidedActualGuard_iff
#print axioms actualCompact_diagonal_oneSidedPaidLocalGuard

#print axioms actualCompact_of_actualPaidLocalGuard
#print axioms actualCompact_diagonal_paidLocalGuard

end PNPBlueprint.FixedAlternation.NativeSafety
