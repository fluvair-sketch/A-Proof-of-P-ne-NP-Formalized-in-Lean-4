import CoastDecoder

/-! The source-local guard rule from the original archive. The
FORBID field decomposition is bundled as in CoastDecoder. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode

/- Source: AnyLocalGuardActualQ.lean, lines 5–113
   Combined FORBID decomposition and local namespace. -/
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
      obtain ⟨ht0,h1,h2,h3,ha⟩ := forbid_fields state row t m a v hdec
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

end KnotRoundTrip.Next.Coast.Native
