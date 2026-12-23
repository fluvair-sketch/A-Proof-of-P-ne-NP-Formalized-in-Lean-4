import CoastEncode

/-! A successfully evaluated native row needs just ONE of its
literal values preserved. In a KEEP row use either its true head
or one false premise in the six ordered, alias-aware old pairs.
The value comes from the same fixed oracle in every row. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode
open scoped Classical
noncomputable section
variable {k t j w d B T : ℕ} {raw : TMDesc}

variable {c : Cfg 1 raw.toTM.Q} {R : Bits → Bool}

def check (raw : TMDesc) (w d : ℕ) (c : Cfg 1 raw.toTM.Q)
    (state : ℕ → Option raw.toTM.Q) (R : Bits → Bool) (r : Bits) :=
  testTrialBits raw.toTM c d w state (applyAt raw w R) r

theorem one (r : Trial 2 raw.toTM.Q)
    (h : testTrial raw.toTM c d (applyAt raw w R) r=true) :
    ∃ x : Bits, x.length=width w ∧ ∀ G : Bits → Bool, G x=R x →
      testTrial raw.toTM c d (applyAt raw w G) r=true := by
  cases r with
  | initial a =>
    refine ⟨query raw w 0 (viewMeta c) a (fun j => viewCell c (a j)),fixed _ _ _,
      fun G q => ?_⟩
    simpa only [testTrial,applyAt,q] using h
  | forbid t m a v =>
    refine ⟨query raw w t m a v,fixed _ _ _,fun G q => ?_⟩
    simpa only [testTrial,applyAt,q] using h
  | closure t m a v =>
    let tm := raw.toTM
    let E := extendAddr m a
    let wr := v (.inr false)
    let wo := v (.inr true)
    let top := query raw w (t+1) (nextMeta tm c.input.cells m wr wo) a
        (fun i => nextCell tm c.input.cells m wr wo (a i) (v (.inl i)))
    have len : top.length=width w := fixed _ _ _
    let eligible := t<d ∧ m.state≠tm.qhalt ∧ distinctB a=true ∧ consistentB E v=true
    let previous := fun (f : Fin 2 → Fin 2 ⊕ Bool) => query raw w t m
        (fun i => E (f i)) (fun i => v (f i))
    let pred := fun (A : Bits → Bool) (f : Fin 2 → Fin 2 ⊕ Bool) =>
      if distinctB (fun i => E (f i)) then A (previous f) else true
    have view (A : Bits → Bool) :
        testTrial tm c d (applyAt raw w A) (.closure t m a v)=true ↔
        (eligible → testAllKeep (pred A)=true → A top=true) := by
      change (if eligible then if testAllKeep (pred A) then A top else true else true)=true ↔ _
      by_cases t : eligible <;> by_cases p : testAllKeep (pred A)=true <;> simp [t,p]
    by_cases ok : eligible
    · by_cases head : R top=true
      · exact ⟨top,len,fun _ q => (view _).mpr fun _ _ => q.trans head⟩
      have u : ¬(∀ O (ho : O∈omittedPairs 2), pred R (keepSelector O ho)=true) :=
        fun p => head ((view R).mp h ok ((testAllKeep_iff _).mpr p))
      push Not at u
      obtain ⟨O,g,x⟩ := u
      let f := keepSelector O g
      refine ⟨previous f,fixed _ _ _,fun G q => (view G).mpr ?_⟩
      intro _ p
      have a : pred G f=true := (testAllKeep_iff _).mp p O g
      have b : pred R f=true := by simpa only [pred,q] using a
      exact (x b).elim
    exact ⟨top,len,fun _ _ => (view _).mpr fun e => (ok e).elim⟩

theorem one_row {state : ℕ → Option raw.toTM.Q} (r : Bits) (h : check raw w d c state R r=true) :
    ∃ x : Bits, x.length=width w ∧ ∀ G : Bits → Bool, G x=R x →
      check raw w d c state G r=true := by
  unfold check testTrialBits at h ⊢
  cases a : decodeTrialBits (k:=2) w state r with
  | none => exact ⟨List.replicate _ false,List.length_replicate,fun _ _ => rfl⟩
  | some e =>
    rw [a] at h
    exact one e h
end
end KnotRoundTrip.Next.Coast.Native
