import PNPBlueprint.SingleClockActualCompactSupplyOnly

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

def QuietRejectLocal {k : Nat} {Q : Type} (S : Q → Prop) : LocalInv k Q :=
  fun _ m a v => S m.state ∧ ∀ i, a i = .out 1 → v i ≠ Γ.one

/-- A syntactic rejecting region of the actual local transition relation.
The guard is universal over physical metadata and head symbols; only
states in this genuine region may be abstracted. -/
def QuietRegionStep (tm : TM 1) (I : Nat → Γ) (S : tm.Q → Prop) : Prop :=
  ∀ (m : Meta tm.Q) (vw vo old : Γ), S m.state → m.state ≠ tm.qhalt → old ≠ Γ.one →
    S (nextMeta tm I m vw vo).state ∧
      nextCell tm I m vw vo (.out 1) old ≠ Γ.one

theorem quietRejectLocal_advance {k : Nat} {tm : TM 1} {I : Nat → Γ}
    (S : tm.Q → Prop) (hs : QuietRegionStep tm I S) (d : Nat) :
    LocalAdvance (k:=k) tm I d (QuietRejectLocal S) := by
  intro t ht m a v hn ha hc hall
  have hold : QuietRejectLocal S t m a (fun i => v (.inl i)) :=
    hall Sum.inl (fun _ _ h => h) ha
  obtain ⟨hS,hcell⟩ := hold
  refine ⟨(hs m (v (.inr false)) (v (.inr true)) Γ.blank hS hn (by decide)).1,?_⟩
  intro i hi
  change nextCell tm I m (v (.inr false)) (v (.inr true)) (a i) (v (.inl i)) ≠ Γ.one
  rw [hi]
  exact (hs m (v (.inr false)) (v (.inr true)) (v (.inl i)) hS hn (hcell _ hi)).2

theorem quietRejectLocal_forbids {k : Nat} (tm : TM 1) (S : tm.Q → Prop) (d : Nat) :
    RejectsHaltOne (k:=k) tm d (QuietRejectLocal S) := by
  rintro _ _ _ _ _ _ _ ⟨i,hi,ho⟩ ⟨_,h⟩
  exact h i hi ho

/-- Retain the exact physical prefix and replace all subsequent metadata
and mutable cells (other than actual output cell 1) by a safe superset. -/
def QuietTraceSplit {k : Nat} (tm : TM 1) (c : Cfg 1 tm.Q)
    (cut B : Nat) (S : tm.Q → Prop) : LocalInv k tm.Q :=
  fun t m a v => if t < cut then ActualTraceInv tm c t m a v else
    metaAtMost (B+t) m ∧ QuietRejectLocal S t m a v

private theorem quietNextRadius {tm : TM 1} (I : Nat → Γ)
    (m : Meta tm.Q) (vw vo : Γ) (B t : Nat) (h : metaAtMost (B+t) m) :
    metaAtMost (B+(t+1)) (nextMeta tm I m vw vo) := by
  have mv (p : Nat) (dir : Dir3) : moveIndex p dir ≤ p+1 := by
    cases dir <;> simp [moveIndex] <;> omega
  obtain ⟨h1,h2,h3⟩ := h
  unfold metaAtMost nextMeta
  dsimp only
  exact ⟨(mv _ _).trans (by omega),(mv _ _).trans (by omega),(mv _ _).trans (by omega)⟩


theorem quietTraceSplit_advance {k : Nat} (hk : 0 < k) {tm : TM 1} {c enter : Cfg 1 tm.Q}
    (cut B d : Nat) (S : tm.Q → Prop) (hs : QuietRegionStep tm c.input.cells S)
    (henter : probeExact tm cut c = some enter)
    (hrad : metaAtMost (B+cut) (viewMeta enter))
    (hstate : S enter.state) (hcell : enter.output.cells 1 ≠ Γ.one) :
    LocalAdvance (k:=k) tm c.input.cells d (QuietTraceSplit tm c cut B S) := by
  intro t ht m a v hn ha hc hall
  by_cases hp : t < cut
  · have hv := actualTraceAdvance (k:=k) tm c d hk t ht m a v hn ha hc
      (fun g hg hi => by simpa [QuietTraceSplit,hp] using hall g hg hi)
    by_cases hnxt : t+1 < cut
    · simpa [QuietTraceSplit,hnxt] using hv
    · have hEq : t+1=cut := by omega
      obtain ⟨actual,ha',hm,hv'⟩ := hv
      have he : actual=enter := by
        rw [hEq,henter] at ha'
        exact (Option.some.inj ha').symm
      subst actual
      simp only [QuietTraceSplit,hnxt,if_false]
      refine ⟨?_,?_,?_⟩
      · rw [hm,hEq]
        exact hrad
      · change S (nextMeta tm c.input.cells m (v (.inr false)) (v (.inr true))).state
        rw [hm]
        exact hstate
      · intro i hi
        have H := hv' i
        dsimp only at H
        rw [hi] at H
        change _ = enter.output.cells 1 at H
        simpa [QuietRejectLocal,hi,H] using hcell
  · have hv := quietRejectLocal_advance (k:=k) S hs d t ht m a v hn ha hc
      (fun g hg hi => ((by simpa [QuietTraceSplit,hp] using hall g hg hi) :
        metaAtMost (B+t) m ∧ QuietRejectLocal S t m
          (fun i => extendAddr m a (g i)) (fun i => v (g i))).2)
    have hradNow : metaAtMost (B+t) m := ((by
      simpa [QuietTraceSplit,hp,extendAddr] using hall Sum.inl (fun _ _ h => h) ha) :
      metaAtMost (B+t) m ∧ QuietRejectLocal S t m a (fun i => v (.inl i))).1
    have hb : ¬ t+1 < cut := by omega
    simpa [QuietTraceSplit,hb] using And.intro (quietNextRadius _ _ _ _ _ _ hradNow) hv


theorem quietTraceSplit_init {k : Nat} {tm : TM 1} (c : Cfg 1 tm.Q)
    (cut B : Nat) (hc : 0 < cut) (S : tm.Q → Prop) (a : Fin k → Writable) :
    QuietTraceSplit tm c cut B S 0 (viewMeta c) a (fun i => viewCell c (a i)) :=
  by simpa [QuietTraceSplit,hc] using (show ActualTraceInv tm c 0 (viewMeta c) a
    (fun i => viewCell c (a i)) from ⟨c,rfl,rfl,fun _ => rfl⟩)

theorem quietTraceSplit_forbids {k : Nat} {tm : TM 1} {c enter : Cfg 1 tm.Q}
    (cut B d : Nat) (S : tm.Q → Prop) (henter : probeExact tm cut c = some enter) :
    RejectsHaltOne (k:=k) tm d (QuietTraceSplit tm c cut B S) := by
  intro t ht m hm a v hi hV hh
  by_cases hp : t < cut
  · have h : ActualTraceInv tm c t m a v := by simpa [QuietTraceSplit,hp] using hh
    obtain ⟨f,hf,hme,hcell⟩ := h
    have hhalt : tm.halted f := by rw [hme] at hm; exact hm
    have hl := tm.reachesIn_le_halt ((probeExact_iff _ _ _ _).mp henter)
      ((probeExact_iff _ _ _ _).mp hf) hhalt
    omega
  · have hh' : metaAtMost (B+t) m ∧ QuietRejectLocal S t m a v := by
      simpa [QuietTraceSplit,hp] using hh
    exact quietRejectLocal_forbids tm S d t ht m hm a v hi hV hh'.2

theorem quietTraceSplit_radius {k : Nat} {tm : TM 1} {c : Cfg 1 tm.Q}
    (cut B : Nat) (S : tm.Q → Prop)
    (hB : metaAtMost B (viewMeta c)) {t m a v}
    (h : QuietTraceSplit (k:=k) tm c cut B S t m a v) :
    metaAtMost (B+t) m := by
  by_cases hp : t < cut
  · have hP : ActualTraceInv tm c t m a v := by simpa [QuietTraceSplit,hp] using h
    obtain ⟨a',hR,rfl,hValues⟩ := hP
    have hr := (probeExact_iff _ _ _ _).mp hR
    clear hR hp h hValues
    induction hr generalizing B with
    | zero => simpa using hB
    | @step q q' n f hs hr ih =>
      obtain ⟨_,hm,_⟩ := exactLocalStep hs rfl
      have p := quietNextRadius q.input.cells (viewMeta q) (viewCell q (.work (q.work 0).head))
        (viewCell q (.out q.output.head)) B 0 (by simpa using hB)
      rw [← hm] at p
      simpa [Nat.add_assoc,Nat.add_comm 1 n] using ih (B+1) p
  · have hP : metaAtMost (B+t) m ∧ QuietRejectLocal S t m a v := by
      simpa [QuietTraceSplit,hp] using h
    exact hP.1

private theorem quietTraceFieldFit (row : List Bool) (o w : Nat) :
    Nat.fromBits ((row.drop o).take w) < 2^w := by
  exact (Nat.fromBits_lt_pow_length _).trans_le
    (Nat.pow_le_pow_right (by decide) (by simp [List.length_take]))

private theorem quietInitialAddrFits {k : Nat} (w : Nat) (row : List Bool) (i : Fin k) :
    addressAtMost (2^w-1) (initialAddr w row i) := by
  unfold initialAddr
  dsimp only
  split <;> exact Nat.le_sub_one_of_lt (quietTraceFieldFit _ _ _)

private theorem quietOldAddrFits {k : Nat} {Q : Type} (w : Nat) (m : Meta Q)
    (a : Fin k → Writable)
    (hw : m.workHead < 2^w) (ho : m.outHead < 2^w)
    (ha : ∀ i, addressAtMost (2^w-1) (a i)) (j : Fin k ⊕ Bool) :
    addressAtMost (2^w-1) (extendAddr m a j) := by
  cases j with
  | inl i => exact ha i
  | inr b => cases b
             · exact Nat.le_sub_one_of_lt hw
             · exact Nat.le_sub_one_of_lt ho

theorem quietSplit_all_original_rows {k : Nat} (tm : TM 1) (c enter : Cfg 1 tm.Q)
    (B d cut w : Nat) (S : tm.Q → Prop) (state : Nat → Option tm.Q) (A : BoolInv k tm.Q)
    (hk : 0 < k) (hB : metaAtMost B (viewMeta c)) (hW : B+d < 2^w)
    (hc : 0 < cut) (hs : QuietRegionStep tm c.input.cells S)
    (henter : probeExact tm cut c = some enter) (hCr : metaAtMost (B+cut) (viewMeta enter))
    (hCs : S enter.state) (hCo : enter.output.cells 1 ≠ Γ.one)
    (exactReader : ∀ t m a v, NativeFits w t m a →
      (A t m a v = true ↔ QuietTraceSplit tm c cut B S t m a v)) :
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
        · exact quietTraceSplit_init c cut B hc S a
        · intro i
          rw [ha]
          exact quietInitialAddrFits _ _ _
      · rfl
    | closure t m a v =>
      obtain ⟨ht0,_,h1,h2,h3,ha,hv0⟩ := closure_decoded_original_fields state row t m a v hdec
      have Ft : t < 2^w := by rw [ht0]; exact quietTraceFieldFit _ _ _
      have F1 : m.inputHead < 2^w := by rw [h1]; exact quietTraceFieldFit _ _ _
      have F2 : m.workHead < 2^w := by rw [h2]; exact quietTraceFieldFit _ _ _
      have F3 : m.outHead < 2^w := by rw [h3]; exact quietTraceFieldFit _ _ _
      have Fa (i : Fin k) : addressAtMost (2^w-1) (a i) := by rw [ha]; exact quietInitialAddrFits w row i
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
              QuietTraceSplit tm c cut B S t m (fun i => extendAddr m a (g i)) (fun i => v (g i)) := by
            apply (exactReader _ _ _ _ ⟨Ft,F1,F2,F3,fun i => quietOldAddrFits w m a F2 F3 Fa (g i)⟩).mp
            obtain ⟨O,ho,hgo⟩ := all_mono_selectors_covered g hsort
            subst g
            have htested := (testAllKeep_iff _).mp hAll O ho
            simpa only [if_pos ((distinctB_correct _).mpr hinj)] using htested
          have hn := quietTraceSplit_advance hk cut B d S ‹QuietRegionStep tm c.input.cells S› henter hCr hCs hCo
            t ht m a v hs inject ((consistentB_correct _ _).mp hv) held
          obtain ⟨hq1,hq2,hq3⟩ := quietTraceSplit_radius cut B S hB hn
          have hwNext : NativeFits w (t+1) (nextMeta tm c.input.cells m (v (.inr false)) (v (.inr true))) a := by
            exact ⟨by omega,by omega,by omega,by omega,Fa⟩
          exact (exactReader _ _ _ _ hwNext).mpr hn
        · rfl
      · rfl
    | forbid t m a v =>
      obtain ⟨ht0,_,h1,h2,h3⟩ := forbidHeaderFields state row t m a v hdec
      obtain ⟨ha,_⟩ := forbid_payload_original state row t m a v hdec
      have hFit : NativeFits w t m a := by
        rw [ht0]
        refine ⟨quietTraceFieldFit _ _ _,by rw [h1]; exact quietTraceFieldFit _ _ _,by rw [h2]; exact quietTraceFieldFit _ _ _,
          by rw [h3]; exact quietTraceFieldFit _ _ _,fun i => by rw [ha]; exact quietInitialAddrFits w row i⟩
      simp only [testTrial]
      split
      · next hg =>
        rcases hg with ⟨ht,hm,hdist,hDanger⟩
        cases hA : A t m a v
        · rfl
        · exact False.elim (quietTraceSplit_forbids cut B d S henter t ht m hm a v
            ((distinctB_correct _).mp hdist) ((dangerB_correct _ _).mp hDanger)
            ((exactReader _ _ _ _ hFit).mp hA))
      · rfl



theorem quietSplit_supplies_actual_Q {j : Nat} (D : TM j) (k pad cut : Nat)
    (budget : Polynomial Nat) (hk : 0 < k) (hc : 0 < cut)
    (C : RawCircuit) (size : C.encode.length ≤ budget.eval (selfPacket (nativePackedCompilerTM D) pad).length) :
    let raw := fixedNativeDesc D
    let desc := encodeDesc raw
    let junk := List.replicate pad false
    let total := (desc++junk).length.bits
    let B := compactPacketRadius k desc total
    let w := uniformShortClockWidth raw.w k desc total
    let s := rawCompilerCheckpoint D junk
    ∀ (enter : Cfg 1 raw.toTM.Q) (S : raw.toTM.Q → Prop),
      QuietRegionStep raw.toTM s.input.cells S →
      probeExact raw.toTM cut s = some enter → metaAtMost (B+cut) (viewMeta enter) →
      S enter.state → enter.output.cells 1 ≠ Γ.one →
      (∀ t m a v, NativeFits w t m a →
        (invariantOfCode (k:=k) raw w C t m a v = true ↔
          QuietTraceSplit raw.toTM s cut B S t m a v)) →
      selfPacket (nativePackedCompilerTM D) pad ∈ actualCompactQ k budget := by
  dsimp only
  intro enter S hs he hcr hcs hco hReader
  obtain ⟨hf,hp⟩ := actualPhaseCanonical_checks D
  apply (uniformCompactLanguage_faithful D k pad actualMeteredPhaseWord budget hf hp).mpr
  refine ⟨C,size,?_⟩
  have hB := fixedNativeRadius_heads D k (List.replicate pad false)
  have hW := (uniformShortClock_fits (fixedNativeDesc D).w k (encodeDesc (fixedNativeDesc D))
    (encodeDesc (fixedNativeDesc D)++List.replicate pad false).length.bits).1
  intro row _
  exact quietSplit_all_original_rows _ _ enter _ _ cut _ S _ _ hk hB hW hc hs he hcr hcs hco hReader row


/-- Any compatible safe invariant giving the genuine unchanged Q's
membership contradicts one actual correctly bounded own run. A safe
supply does not have to read the exact rejecting trace. -/
theorem actualCompact_no_own_acceptance_of_quadratic {j : Nat} (D : TM j) (k pad : Nat)
    (budget : Polynomial Nat) (hk : 0 < k)
    (hRun : PacketRunAt (actualCompactQ k budget) (fun N => (N+1)^2)
      (nativePackedCompilerTM D) pad) :
    selfPacket (nativePackedCompilerTM D) pad ∉ actualCompactQ k budget := by
  intro hIn
  obtain ⟨hf,hp⟩ := actualPhaseCanonical_checks D
  obtain ⟨T,ht,c,hr,hh,hbit⟩ := nativeQuadraticPacket_rawReplay D k pad hRun
  exact (uniformCompactLanguage_sound D k pad T actualMeteredPhaseWord budget hf hp hk c hr hh
    (hbit.mp hIn) ht) hIn

end PNPBlueprint.FixedAlternation.NativeSafety
