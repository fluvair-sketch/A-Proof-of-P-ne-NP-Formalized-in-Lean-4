import ThirdNative
import Mathlib.Tactic.FinCases

/-! A two-slot transition lemma for the original native checker.
A protection interval can be entered, left and re-entered. Before
entry, arbitrarily many positive writes are permitted. In the active
part only a new positive write or a surviving old ONE on entry can
defeat the output condition. Every old read is taken from the same
ordered KEEP row, including the two compulsory writable reads. -/
namespace CoastlineQ.NativeJoin
open Complexity Complexity.TM KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section
abbrev Loc := Fin 2 → Writable
abbrev Ink := Fin 2 → Γ
abbrev Old := Fin 2 ⊕ Bool → Γ
abbrev Stage (Q : Type) := ℕ → Meta Q → Bool

def clean (a : Writable) (s : Γ) : Bool :=
  match a with
  | .work _ => true
  | .out _ => decide (s≠Γ.one)

def safePair (a : Loc) (v : Ink) := clean (a 0) (v 0) && clean (a 1) (v 1)
def late {Q : Type} (A : BoolInv 2 Q) (on : Stage Q) : BoolInv 2 Q :=
  fun t m a v => A t m a v && (!on t m || safePair a v)

theorem pair_iff (a : Loc) (v : Ink) :
    safePair a v=true ↔ ∀ i : Fin 2, ∀ h, a i = .out h → v i ≠ Γ.one := by
  have one (i : Fin 2) : clean (a i) (v i)=true ↔ ∀ h, a i = .out h → v i ≠ Γ.one := by
    cases a i <;> simp [clean]
  rw [safePair,Bool.and_eq_true,one,one]
  exact ⟨fun p i => by fin_cases i;exact p.1;exact p.2,fun h => ⟨h _,h _⟩⟩

theorem late_iff {Q : Type} (A : BoolInv 2 Q) (on : Stage Q) (t : ℕ)
    (m : Meta Q) (a : Loc) (v : Ink) :
    late A on t m a v=true ↔ A t m a v=true ∧ (on t m=true → safePair a v=true) := by
  cases e : on t m <;> simp [late,e]

def readSlots (i : Fin 2) : Fin 2 ⊕ Bool := .inr (decide (i≠0))
def heads {Q : Type} (m : Meta Q) : Loc :=
  fun i => if i=0 then .work m.workHead else .out m.outHead
def letters (wr out : Γ) : Ink := fun i => if i=0 then wr else out

theorem prior_at {Q : Type} {A : BoolInv 2 Q} {t : ℕ} {m : Meta Q}
    {a : Loc} {v : Old} (h : prior A t m a v=true)
    (f : Fin 2 → Fin 2 ⊕ Bool) (mono : StrictMono (fun i => rowIndex (f i)))
    (inj : Function.Injective (fun i => extendAddr m a (f i))) :
    A t m (fun i => extendAddr m a (f i)) (fun i => v (f i))=true := by
  obtain ⟨O,u,rfl⟩ := all_mono_selectors_covered f mono
  have tst := (testAllKeep_iff _).mp h O u
  simpa only [ite_eq_left ((distinctB_correct _).mpr inj)] using tst

theorem heads_available {Q : Type} {A : BoolInv 2 Q} {t : ℕ} {m : Meta Q}
    {a : Loc} {v : Old} (h : prior A t m a v=true) :
    A t m (heads m) (letters (v (.inr false)) (v (.inr true)))=true := by
  have e : (fun i => extendAddr m a (readSlots i))=heads m := by
    funext i;fin_cases i <;> rfl
  have p : (fun i => v (readSlots i))=letters (v (.inr false)) (v (.inr true)) := by
    funext i;fin_cases i <;> rfl
  have ord : StrictMono (fun i => rowIndex (readSlots i)) := by
    intro x y l;fin_cases x <;> fin_cases y <;> first | exact False.elim (by revert l;decide) | decide
  have ok : Function.Injective (heads m) := by
    intro x y q;fin_cases x <;> fin_cases y <;> simp [heads] at q ⊢
  rw [←e,←p]
  exact prior_at h _ ord (by rw [e];exact ok)

variable (M : TM 1) (c : Cfg 1 M.Q) (d : ℕ) (A : BoolInv 2 M.Q) (on : Stage M.Q)
def future (M : TM 1) (c : Cfg 1 M.Q) (m : Meta M.Q) (v : Old) :=
  nextMeta M c.input.cells m (v (.inr false)) (v (.inr true))

/-- The upstream tests refer only to the old admission predicate,
the actual transition, and values on the current KEEP row. -/
structure Source : Prop where
  seed : ∀ a : Loc, Function.Injective a → A 0 (viewMeta c) a (fun i => viewCell c (a i))=true
  transfer : LocalAdvance M c.input.cells d (asProp A)
  initially : on 0 (viewMeta c)=true → ∀ h, c.output.cells h≠Γ.one
  atHalt : ∀ t≤d, ∀ m : Meta M.Q, m.state=M.qhalt → on t m=true
  write : ∀ t<d, ∀ (m : Meta M.Q) (wr o : Γ), m.state≠M.qhalt →
    on (t+1) (nextMeta M c.input.cells m wr o)=true →
    late A on t m (heads m) (letters wr o)=true → m.outHead≠0 →
    (M.δ m.state (c.input.cells m.inputHead) (fun _ => wr) o).2.2.1.toΓ≠Γ.one
  entry : ∀ t<d, ∀ (m : Meta M.Q) (a : Loc) (v : Old),
    m.state≠M.qhalt → Function.Injective a → Consistent (extendAddr m a) v →
    prior A t m a v=true → on t m=false → on (t+1) (future M c m v)=true →
    ∀ i : Fin 2, ∀ h, a i = .out h → ¬(m.outHead≠0 ∧ h=m.outHead) → v (.inl i)≠Γ.one

variable {M c d A on}

theorem keep_row (src : Source M c d A on) {t : ℕ} (lt : t<d)
    (m : Meta M.Q) (a : Loc) (v : Old) (go : m.state≠M.qhalt)
    (inj : Function.Injective a) (cons : Consistent (extendAddr m a) v)
    (old : prior (late A on) t m a v=true) :
    late A on (t+1) (future M c m v) a
      (fun i => nextCell M c.input.cells m (v (.inr false)) (v (.inr true))
        (a i) (v (.inl i)))=true := by
  have first : prior A t m a v=true := by
    have decomp : late A on=meet A (fun t m a v => !on t m || safePair a v) := rfl
    rw [decomp,prior_meet,Bool.and_eq_true] at old
    exact old.1
  have actual := heads_available old
  have target : late A on t m a (fun i => v (.inl i))=true :=
    prior_at old Sum.inl (fun _ _ h => h) inj
  rw [late_iff]
  refine ⟨src.transfer t lt m a v go inj cons (prior_at first),fun active => ?_⟩
  apply (pair_iff _ _).mpr
  intro i h slot
  rw [slot,nextCell]
  split
  · rename_i e
    exact src.write _ lt m _ _ go active actual e.1
  · rename_i e
    cases phase : on t m with
    | false => exact src.entry t lt m a v go inj cons first phase active i h slot e
    | true => exact (pair_iff _ _).mp ((late_iff _ _ _ _ _ _).mp target |>.2 phase) i h slot

theorem every_trial (src : Source M c d A on) (z : Trial 2 M.Q) :
    testTrial M c d (late A on) z=true := by
  cases z with
  | initial a =>
    simp only [testTrial]
    split
    · rename_i ok
      rw [late_iff]
      refine ⟨src.seed a ((distinctB_correct _).mp ok),fun active => (pair_iff _ _).mpr ?_⟩
      intro i h p
      simp only [p,viewCell]
      exact src.initially active h
    · rfl
  | closure t m a v =>
    simp only [testTrial]
    split
    · rename_i u
      split
      · rename_i h
        exact keep_row src u.1 m a v u.2.1 ((distinctB_correct _).mp u.2.2.1)
          ((consistentB_correct _ _).mp u.2.2.2) h
      · rfl
    · rfl
  | forbid t m a v =>
    simp only [testTrial]
    split
    · rename_i u
      obtain ⟨i,slot,one⟩ := (dangerB_correct _ _).mp u.2.2.2
      have no : late A on t m a v≠true := by
        intro yes
        have g := ((late_iff _ _ _ _ _ _).mp yes).2 (src.atHalt t u.1 m u.2.1)
        exact (pair_iff _ _).mp g i 1 slot one
      simp [no]
    · rfl

end
end CoastlineQ.NativeJoin
#print axioms CoastlineQ.NativeJoin.heads_available
#print axioms CoastlineQ.NativeJoin.keep_row
#print axioms CoastlineQ.NativeJoin.every_trial
