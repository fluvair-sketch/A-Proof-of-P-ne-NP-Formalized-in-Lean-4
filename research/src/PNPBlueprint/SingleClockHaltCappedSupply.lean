import PNPBlueprint.SingleClockActualTraceSupply

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

theorem probeExact_none_after_halt {tm : TM 1} {c f : Cfg 1 tm.Q} {t T : Nat}
    (h : tm.reachesIn T c f) (halt : tm.halted f) (late : T < t) :
    probeExact tm t c = none := by
  cases he : probeExact tm t c with
  | none => rfl
  | some q =>
    exact False.elim (Nat.not_le_of_lt late
      (tm.reachesIn_le_halt ((probeExact_iff _ _ _ _).mp he) h halt))

/-- Source frame says true immutable marker and true blank exterior on both
writable tapes. It is not a bound on the number of mutable states. -/
def WritableBlankFrame {Q : Type} (B : Nat) (c : Cfg 1 Q) : Prop :=
  viewCell c (.work 0) = Γ.start ∧ viewCell c (.out 0) = Γ.start ∧
    ∀ a, ¬ addressAtMost B a → viewCell c a = Γ.blank

theorem probeExact_writableFrame {tm : TM 1} {c f : Cfg 1 tm.Q} {B t : Nat}
    (hs : probeExact tm t c = some f) (hm : metaAtMost B (viewMeta c))
    (hf : WritableBlankFrame B c) :
    WritableBlankFrame (B+t) f := by
  have hr := (probeExact_iff _ _ _ _).mp hs
  clear hs
  induction hr generalizing B with
  | zero => simpa using hf
  | @step c c' n f hstep hrun ih =>
    obtain ⟨_,hmeta,hcell⟩ := exactLocalStep hstep rfl
    have hB' : metaAtMost (B+1) (viewMeta c') := by
      apply probeExactRadius (tm:=tm) (t:=1) _ hm
      exact (probeExact_iff _ _ _ _).mpr (.step hstep .zero)
    have hstepFrame : WritableBlankFrame (B+1) c' := by
      obtain ⟨hm0,ho0,blank⟩ := hf
      obtain ⟨_,hw,ho⟩ := hm
      refine ⟨?_,?_,?_⟩
      · rw [hcell]
        by_cases he : (viewMeta c).workHead = 0
        · simp [nextCell,hm0,he]
        · simp [nextCell,hm0,he,Ne.symm he]
      · rw [hcell]
        by_cases he : (viewMeta c).outHead = 0
        · simp [nextCell,ho0,he]
        · simp [nextCell,ho0,he,Ne.symm he]
      · intro a dha
        rw [hcell]
        cases a with
        | work q =>
          have hq : B+1 < q := Nat.lt_of_not_ge dha
          have hsame : q ≠ (viewMeta c).workHead := by omega
          simpa [nextCell,hsame] using blank (.work q) (by change ¬q≤B; omega)
        | out q =>
          have hq : B+1 < q := Nat.lt_of_not_ge dha
          have hsame : q ≠ (viewMeta c).outHead := by omega
          simpa [nextCell,hsame] using blank (.out q) (by change ¬q≤B; omega)
    simpa only [Nat.add_assoc,Nat.add_comm 1 n] using ih hB' hstepFrame

private noncomputable def fitsMaskAddr (C : Nat) (a : Writable) : Writable :=
  @ite _ (addressAtMost C a) (Classical.propDecidable _)
    a (.work 0)

private noncomputable def fitsMaskVal (C : Nat) (a : Writable) (v : Γ) : Γ :=
  @ite _ (addressAtMost C a) (Classical.propDecidable _)
    v Γ.start

/-- Wrap an exact old-width reader without looking at posthalt states.
High newly representable addresses are checked as blank, then mapped to
an actual known marker for the old call. We never silently truncate a
large address to an unrelated writable cell. -/
noncomputable def haltCappedReader {k : Nat} {Q : Type} (w T : Nat)
    (A : BoolInv k Q) : BoolInv k Q :=
  fun t m a v =>
    @ite _ (t ≤ T ∧ metaAtMost (2^w-1) m ∧
      ∀ i, ¬ addressAtMost (2^w-1) (a i) → v i = Γ.blank) (Classical.propDecidable _)
      (A t m (fun i => fitsMaskAddr (2^w-1) (a i)) (fun i => fitsMaskVal (2^w-1) (a i) (v i))) false

theorem haltCappedReader_exact {k : Nat} {tm : TM 1} (c f : Cfg 1 tm.Q) (B T w : Nat)
    (h : tm.reachesIn T c f) (halt : tm.halted f) (hm : metaAtMost B (viewMeta c))
    (frame : WritableBlankFrame B c) (fit : B+T < 2^w) (A : BoolInv k tm.Q)
    (exactOld : ∀ t m a v, NativeFits w t m a →
      (A t m a v = true ↔ ActualTraceInv tm c t m a v)) :
    ∀ t m a v, haltCappedReader w T A t m a v = true ↔ ActualTraceInv tm c t m a v := by
  classical
  intro t m a v
  let L := 2^w-1
  let a' := fun i => fitsMaskAddr L (a i)
  let v' := fun i => fitsMaskVal L (a i) (v i)
  let guard := t ≤ T ∧ metaAtMost L m ∧ ∀ i, ¬addressAtMost L (a i) → v i = Γ.blank
  have he : haltCappedReader w T A t m a v = @ite Bool guard (Classical.propDecidable _) (A t m a' v') false := rfl
  have hGeom (q : Cfg 1 tm.Q) (hq : probeExact tm t c = some q) (ht : t ≤ T) :
      viewCell q (.work 0) = Γ.start ∧ ∀ a, ¬addressAtMost L a → viewCell q a = Γ.blank := by
    obtain ⟨h0,_,hF⟩ := probeExact_writableFrame hq hm frame
    refine ⟨h0,fun a e => hF a ?_⟩
    cases a with
    | work p =>
      change ¬ p ≤ L at e
      change ¬ p ≤ B+t
      unfold L at e
      omega
    | out p =>
      change ¬ p ≤ L at e
      change ¬ p ≤ B+t
      unfold L at e
      omega
  have hMask : ∀ i, addressAtMost L (a' i) := by
    intro i
    unfold a' fitsMaskAddr
    by_cases ha : addressAtMost L (a i)
    · rw [if_pos ha]; exact ha
    · rw [if_neg ha]; exact Nat.zero_le _
  constructor
  · intro hread
    rw [he] at hread
    by_cases hg : guard
    · rw [if_pos hg] at hread
      rcases hg with ⟨ht,⟨hI,hW,hO⟩,hBlank⟩
      have size : NativeFits w t m a' := by
        dsimp only [L] at hI hW hO
        have hpos := Nat.two_pow_pos w
        exact ⟨by omega,by omega,by omega,by omega,hMask⟩
      obtain ⟨q,hq,hMeta,hV⟩ := (exactOld _ _ _ _ size).mp hread
      obtain ⟨_,hFar⟩ := hGeom q hq ht
      refine ⟨q,hq,hMeta,fun i => ?_⟩
      by_cases ha : addressAtMost L (a i)
      · simpa [a',v',fitsMaskAddr,fitsMaskVal,ha] using hV i
      · rw [hFar _ ha]
        exact hBlank i ha
    · rw [if_neg hg] at hread
      contradiction
  · rintro ⟨q,hq,hMeta,hV⟩
    have ht := tm.reachesIn_le_halt ((probeExact_iff _ _ _ _).mp hq) h halt
    obtain ⟨hI,hW,hO⟩ := probeExactRadius hq hm
    rw [← hMeta] at hI hW hO
    obtain ⟨h0,hFar⟩ := hGeom q hq ht
    have hg : guard := by
      refine ⟨ht,⟨?_,?_,?_⟩,fun i hi => (hV i).trans (hFar _ hi)⟩
      all_goals unfold L; omega
    have size : NativeFits w t m a' := ⟨by omega,by omega,by omega,by omega,hMask⟩
    have hgood : A t m a' v' = true := by
      apply (exactOld _ _ _ _ size).mpr
      refine ⟨q,hq,hMeta,fun i => ?_⟩
      by_cases ha : addressAtMost L (a i)
      · simpa [a',v',fitsMaskAddr,fitsMaskVal,ha] using hV i
      · simp [a',v',fitsMaskAddr,fitsMaskVal,ha,h0]
    rw [he]
    rw [if_pos hg,hgood]

theorem fixedNativeRadius_writableFrame {j : Nat} (D : TM j) (k : Nat) (junk : List Bool) :
    WritableBlankFrame (fixedNativeRadius D k junk) (rawCompilerCheckpoint D junk) := by
  let desc := encodeDesc (fixedNativeDesc D)
  let work := (desc++junk).length.bits
  let out := pair desc work
  have stores (a : Writable) :
      viewCell (rawCompilerCheckpoint D junk) a =
      match a with
      | .work p => (Tape.init (work.map Γ.ofBool)).cells p
      | .out p => (Tape.init (out.map Γ.ofBool)).cells p := by
    have h := checkpointWritable_exact D junk (fun _ : Fin 1 => a) (0 : Fin 1)
    rw [← h]
    cases a <;> rfl
  have Bwork : work.length ≤ fixedNativeRadius D k junk :=
    (Nat.le_succ _).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have Bout : out.length ≤ fixedNativeRadius D k junk :=
    (Nat.le_succ _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  exact ⟨by rw [stores]; rfl,by rw [stores]; rfl,fun a h => by
    rw [stores]
    cases a with
    | work p =>
      change ¬ p ≤ fixedNativeRadius D k junk at h
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      dsimp only
      rw [Tape.init_cells_succ]
      have hi : (work.map Γ.ofBool).length ≤ i := by simp; omega
      rw [List.getElem?_eq_none hi]
      rfl
    | out p =>
      change ¬ p ≤ fixedNativeRadius D k junk at h
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      dsimp only
      rw [Tape.init_cells_succ]
      have hi : (out.map Γ.ofBool).length ≤ i := by simp; omega
      rw [List.getElem?_eq_none hi]
      rfl⟩

/-- The new clock may be arbitrarily larger than T; only its encoded
width hypothesis is used, since the true rejecting halt has no successors. -/
theorem haltCappedReader_all_new_raw_rows {k : Nat} {tm : TM 1}
    (c f : Cfg 1 tm.Q) (B T oldW newW d : Nat)
    (state : Nat → Option tm.Q) (hk : 0 < k)
    (h : tm.reachesIn T c f) (halt : tm.halted f) (rejects : f.output.cells 1 ≠ Γ.one)
    (hm : metaAtMost B (viewMeta c)) (frame : WritableBlankFrame B c)
    (fitOld : B+T < 2^oldW) (fitNew : B+d < 2^newW)
    (A : BoolInv k tm.Q)
    (exactOld : ∀ t m a v, NativeFits oldW t m a →
      (A t m a v = true ↔ ActualTraceInv tm c t m a v)) :
    ∀ row, testTrialBits tm c d newW state (haltCappedReader oldW T A) row = true := by
  exact indexedTrace_all_raw_tests tm c f B d T newW state (haltCappedReader oldW T A)
    hk hm fitNew h halt rejects (fun t m a v _ =>
      haltCappedReader_exact c f B T oldW h halt hm frame fitOld A exactOld t m a v)

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.probeExact_none_after_halt
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.probeExact_writableFrame
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.haltCappedReader_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.fixedNativeRadius_writableFrame
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.haltCappedReader_all_new_raw_rows
