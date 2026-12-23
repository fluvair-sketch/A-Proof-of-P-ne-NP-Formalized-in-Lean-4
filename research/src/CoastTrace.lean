import CoastNative

/-! Use the actual deterministic trace before halting. Unreached
times or alternative address assignments are not identified with
true snapshots. The circuit implementing a trace is a separate issue. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode

/- Source: SingleClockActualTraceSupply.lean, lines 6–139
   Original bodies, local namespace. -/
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


/- Source: SingleClockActualTraceSupply.lean, lines 163–181
   Original bodies, local namespace. -/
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

end KnotRoundTrip.Next.Coast.Native
