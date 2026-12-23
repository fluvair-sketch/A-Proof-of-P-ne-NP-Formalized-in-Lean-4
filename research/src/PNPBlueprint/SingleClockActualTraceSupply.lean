import PNPBlueprint.SingleClockFixedNativeAlternationFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

/-- Each of the two extra head reads can be recovered from the same
omission tests, including when its raw address aliases a retained cell. -/
private theorem exactTraceReads {k : Nat} {Q : Type} (hk : 0 < k)
    (m : Meta Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (f : Writable → Γ) (hi : Function.Injective a) (hc : Consistent (extendAddr m a) v)
    (H : ∀ g : Fin k → Fin k ⊕ Bool, StrictMono (fun i => rowIndex (g i)) →
      Function.Injective (fun i => extendAddr m a (g i)) →
      ∀ i, v (g i) = f (extendAddr m a (g i))) :
    ∀ j, v j = f (extendAddr m a j) := by
  have core (i : Fin k) : v (.inl i) = f (a i) :=
    H Sum.inl (fun _ _ h => h) hi i
  intro j
  cases j with
  | inl i => exact core i
  | inr b =>
    let x := extendAddr m a (.inr b)
    by_cases e : ∃ i, a i = x
    · obtain ⟨i,ei⟩ := e
      exact (hc (.inr b) (.inl i) ei.symm).trans ((core i).trans (congrArg f ei))
    · let g : Fin k → Fin k ⊕ Bool := fun i =>
        if h : i.val+1 < k then .inl ⟨i.val+1,h⟩ else .inr b
      have hmono : StrictMono (fun i => rowIndex (g i)) := by
        intro i j hij
        change i.val < j.val at hij
        have h1 : i.val+1 < k := by have := j.isLt; omega
        by_cases h2 : j.val+1 < k
        · simp [g,h1,h2,rowIndex]
          omega
        · cases b <;> simp [g,h1,h2,rowIndex] <;> omega
      have hinj : Function.Injective (fun i => extendAddr m a (g i)) := by
        intro i j h
        by_cases h1 : i.val+1 < k <;> by_cases h2 : j.val+1 < k
        · apply Fin.ext
          have he := hi (show a ⟨i.val+1,h1⟩ = a ⟨j.val+1,h2⟩ by simpa [g,h1,h2,extendAddr] using h)
          exact Nat.add_right_cancel (congrArg Fin.val he)
        · exfalso
          exact e ⟨⟨i.val+1,h1⟩,by simpa [g,h1,h2,extendAddr,x] using h⟩
        · exfalso
          exact e ⟨⟨j.val+1,h2⟩,by simpa [g,h1,h2,extendAddr,x] using h.symm⟩
        · apply Fin.ext
          have := i.isLt
          have := j.isLt
          omega
      let tail : Fin k := ⟨k-1,by omega⟩
      have hf : ¬ tail.val+1 < k := by dsimp [tail]; omega
      simpa [g,hf] using H g hmono hinj tail

/-- Semantic anchor of an indexed trace reader. Once the machine has
halted, exact probe returns none, avoiding arbitrary post-halt metadata.
The numerical clock is not unrolled by the bound proved here. -/
def ActualTraceInv {k : Nat} (tm : TM 1) (c : Cfg 1 tm.Q) : LocalInv k tm.Q :=
  fun t m a v => ∃ actual, probeExact tm t c = some actual ∧
    m = viewMeta actual ∧ ∀ i, v i = viewCell actual (a i)

private theorem exactProbe_snoc (tm : TM 1) (c cf cg : Cfg 1 tm.Q) (t : Nat)
    (h : probeExact tm t c = some cf) (s : tm.step cf = some cg) :
    probeExact tm (t+1) c = some cg := by
  exact (probeExact_iff _ _ _ _).mpr
    (tm.reachesIn_trans ((probeExact_iff _ _ _ _).mp h) (.step s .zero))

private theorem exactProbe_immutable (tm : TM 1) (c cf : Cfg 1 tm.Q) (t : Nat)
    (h : probeExact tm t c = some cf) : cf.input.cells = c.input.cells := by
  have hr := (probeExact_iff _ _ _ _).mp h
  clear h
  induction hr with
  | zero => rfl
  | step hs hr ih => exact ih.trans (exactLocalStep hs rfl).1

theorem actualTraceAdvance {k : Nat} (tm : TM 1) (c : Cfg 1 tm.Q) (d : Nat) (hk : 0 < k) :
    LocalAdvance tm c.input.cells d (ActualTraceInv (k:=k) tm c) := by
  intro t ht m a v hs ha hv hAll
  obtain ⟨q,hq,hm,_⟩ := hAll Sum.inl (fun _ _ h => h) ha
  have hread (g : Fin k → Fin k ⊕ Bool) (ho : StrictMono (fun i => rowIndex (g i)))
      (hg : Function.Injective (fun i => extendAddr m a (g i))) :
      ∀ i, v (g i) = viewCell q (extendAddr m a (g i)) := by
    obtain ⟨q',hq',_,hc⟩ := hAll g ho hg
    have e : q = q' := Option.some.inj (hq.symm.trans hq')
    simpa only [← e] using hc
  have old := exactTraceReads hk m a v (viewCell q) ha hv hread
  have hs' : q.state ≠ tm.qhalt := by
    change (viewMeta q).state ≠ tm.qhalt
    rwa [← hm]
  have e : ∃ nq, tm.step q = some nq := by
    rw [TM.step,if_neg hs']
    exact ⟨_,rfl⟩
  obtain ⟨nq,hstep⟩ := e
  obtain ⟨_,nm,nc⟩ := exactLocalStep hstep (exactProbe_immutable tm c q t hq)
  have tW : v (.inr false) = viewCell q (.work (q.work 0).head) := by
    simpa [hm,extendAddr,viewMeta] using old (.inr false)
  have tO : v (.inr true) = viewCell q (.out q.output.head) := by
    simpa [hm,extendAddr,viewMeta] using old (.inr true)
  refine ⟨nq,exactProbe_snoc tm c q nq t hq hstep,?_,?_⟩
  · rw [hm,tW,tO,nm]
  · intro i
    dsimp only
    rw [hm,tW,tO,show v (.inl i) = viewCell q (a i) from old (.inl i)]
    exact (nc (a i)).symm

private theorem trace_unique_halt (tm : TM 1) {s t : Nat} {c a b : Cfg 1 tm.Q}
    (h : tm.reachesIn s c a) (g : tm.reachesIn t c b)
    (ha : tm.halted a) (hb : tm.halted b) : a = b := by
  induction h generalizing t b with
  | zero =>
    cases g with
    | zero => rfl
    | step hs _ => exact (state_ne_qhalt_of_step hs ha).elim
  | step hs rest ih =>
    cases g with
    | zero => exact (state_ne_qhalt_of_step hs hb).elim
    | step hs' rest' =>
      rw [hs] at hs'
      injection hs' with he
      subst_vars
      exact ih rest' ha hb

theorem actualTraceRejectsHaltOne {k : Nat} (tm : TM 1) (c f : Cfg 1 tm.Q) (d T : Nat)
    (h : tm.reachesIn T c f) (hh : tm.halted f) (hn : f.output.cells 1 ≠ Γ.one) :
    RejectsHaltOne tm d (ActualTraceInv (k:=k) tm c) := by
  rintro t ht m hm a v _ ⟨i,ha,hv⟩ ⟨q,hq,hmq,hv'⟩
  have hhq : tm.halted q := by
    change (viewMeta q).state = tm.qhalt
    rwa [← hmq]
  have H := trace_unique_halt tm h ((probeExact_iff _ _ _ _).mp hq) hh hhq
  apply hn
  have e := hv' i
  rw [← H,ha,hv] at e
  exact e.symm

/-- The genuinely representable typed domain; no promise is made that
the fixed-width code recovers unbounded integers from truncated bytes. -/
def NativeFits {k : Nat} {Q : Type} (w t : Nat) (m : Meta Q) (a : Fin k → Writable) : Prop :=
  t < 2^w ∧ m.inputHead < 2^w ∧ m.workHead < 2^w ∧ m.outHead < 2^w ∧
    ∀ i, addressAtMost (2^w-1) (a i)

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

theorem probeExactRadius {tm : TM 1} {c cf : Cfg 1 tm.Q} {t B : Nat}
    (h : probeExact tm t c = some cf) (hi : metaAtMost B (viewMeta c)) :
    metaAtMost (B+t) (viewMeta cf) := by
  have hr := (probeExact_iff _ _ _ _).mp h
  clear h
  induction hr generalizing B with
  | zero => simpa using hi
  | @step c c' n f hstep hrun ih =>
    obtain ⟨_,hm,_⟩ := exactLocalStep hstep rfl
    have mv (p : Nat) (dir : Dir3) : moveIndex p dir ≤ p+1 := by cases dir <;> simp [moveIndex] <;> omega
    have hc : metaAtMost (B+1) (viewMeta c') := by
      rcases hi with ⟨h1,h2,h3⟩
      rw [hm]
      unfold metaAtMost nextMeta
      dsimp only
      exact ⟨(mv _ _).trans (by exact Nat.add_le_add_right h1 1),
        (mv _ _).trans (by exact Nat.add_le_add_right h2 1),
        (mv _ _).trans (by exact Nat.add_le_add_right h3 1)⟩
    simpa only [Nat.add_assoc,Nat.add_comm 1 n] using ih hc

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
      obtain ⟨ht0,_,h1,h2,h3⟩ := forbidHeaderFields state row t m a v hdec
      obtain ⟨ha,_⟩ := forbid_payload_original state row t m a v hdec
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

theorem indexedTrace_supplies_same_code {j : Nat} (D : TM j) (p budget : Polynomial Nat)
    (k : Nat) (junk : List Bool) (C : RawCircuit) (T : Nat)
    (f : Cfg 1 (fixedNativeDesc D).toTM.Q)
    (hk : 0 < k) (hr : (fixedNativeDesc D).toTM.reachesIn T (rawCompilerCheckpoint D junk) f)
    (hh : (fixedNativeDesc D).toTM.halted f) (hn : f.output.cells 1 ≠ Γ.one)
    (hSize : C.encode.length ≤ budget.eval junk.length)
    (exactReader : ∀ t m a v, NativeFits (fixedNativeWidth D p k junk) t m a →
      (invariantOfCode (k:=k) (fixedNativeDesc D) (fixedNativeWidth D p k junk) C t m a v = true ↔
        ActualTraceInv (fixedNativeDesc D).toTM (rawCompilerCheckpoint D junk) t m a v)) :
    junk ∈ fixedNativeAlternatingLanguage D p k budget := by
  apply fixedNativeAlternating_complete_of_code D p budget k junk C hSize
  intro row _
  have hW : fixedNativeRadius D k junk + fixedNativeDeadline D p junk < 2^(fixedNativeWidth D p k junk) := by
    apply (Nat.lt_size_self _).trans_le
    exact Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  exact indexedTrace_all_raw_tests (fixedNativeDesc D).toTM (rawCompilerCheckpoint D junk)
    f _ _ T _ _ _ hk (fixedNativeRadius_heads D k junk) hW hr hh hn exactReader row

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.actualTraceAdvance
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.actualTraceRejectsHaltOne
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.indexedTrace_all_raw_tests
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.indexedTrace_supplies_same_code
