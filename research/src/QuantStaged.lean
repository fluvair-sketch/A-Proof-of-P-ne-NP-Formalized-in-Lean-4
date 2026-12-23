import QuantRows
import ThirdFeedback

/-! The stage bit is fixed before the valuation. All old premises
include the protection mask. Only the *head* is tested without the
mask when selecting positive forcing rows. This removes the need to
assume that A by itself is a global inductive invariant. -/
namespace CoastlineQ.Quant.Staged
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open NativeJoin (prior late late_iff Stage safePair Loc Old)
open scoped Classical
noncomputable section
variable {α : Type} (P : Packet) (φ : Bits → α) (on : Stage P.D.toTM.Q)

abbrev Row (P : Packet) := Trial 2 P.D.toTM.Q
def active (t : ℕ) (m : Meta P.D.toTM.Q) (a : Loc) (v : Old) :=
  t<P.d ∧ m.state≠P.D.toTM.qhalt ∧ distinctB a=true ∧ consistentB (extendAddr m a) v=true
def bad (t : ℕ) (m : Meta P.D.toTM.Q) (a : Loc) (v : Ink) :=
  t≤P.d ∧ m.state=P.D.toTM.qhalt ∧ distinctB a=true ∧ dangerB a v=true
def after (m : Meta P.D.toTM.Q) (v : Old) := NativeJoin.future P.D.toTM P.cfg m v
def contents (m : Meta P.D.toTM.Q) (a : Loc) (v : Old) : Ink :=
  fun i => nextCell P.D.toTM P.cfg.input.cells m (v (.inr false)) (v (.inr true)) (a i) (v (.inl i))
def initial (a : Loc) : Ink := fun i => viewCell P.cfg (a i)
def protectedAt (s : Finset α) := late (reader P φ s) on

def demand (z : Row P) (s : Finset α) : Prop :=
  match z with
  | .initial a => distinctB a=true → reader P φ s 0 (viewMeta P.cfg) a (initial P a)=true
  | .closure t m a v => active P t m a v → prior (protectedAt P φ on s) t m a v=true →
      reader P φ s (t+1) (after P m v) a (contents P m a v)=true
  | .forbid .. => True

def duty (r : Bits) (s : Finset α) : Prop :=
  match decodeTrialBits (k:=2) P.w P.state r with
  | none => True
  | some z => demand P φ on z s

def checkAt (s : Finset α) (z : Row P) :=
  testTrial P.D.toTM P.cfg P.d (protectedAt P φ on s) z=true
def passes (r : Bits) (s : Finset α) :=
  testTrialBits P.D.toTM P.cfg P.d P.w P.state (protectedAt P φ on s) r=true
def total := ∃ s, ∀ r∈rows P, passes P φ on r s

theorem larger {s t : Finset α} (le : s⊆t)
    {j : ℕ} {m : Meta P.D.toTM.Q} {a : Loc} {v : Ink}
    (h : protectedAt P φ on s j m a v=true) : protectedAt P φ on t j m a v=true := by
  obtain ⟨h,r⟩ := (late_iff _ _ _ _ _ _).mp h
  exact (late_iff _ _ _ _ _ _).mpr ⟨(read P φ t j m a v).mpr (le ((read P φ s j m a v).mp h)),r⟩

theorem past {s t : Finset α} (le : s⊆t)
    {j : ℕ} {m : Meta P.D.toTM.Q} {a : Loc} {v : Old}
    (h : prior (protectedAt P φ on s) j m a v=true) :
    prior (protectedAt P φ on t) j m a v=true := by
  have e : NativeJoin.meet (protectedAt P φ on s) (protectedAt P φ on t)=protectedAt P φ on s := by
    funext u h xs ys
    rw [NativeJoin.meet]
    cases l : protectedAt P φ on s u h xs ys with
    | false => rfl
    | true => rw [larger P φ on le l];rfl
  have eq := NativeJoin.prior_meet (protectedAt P φ on s) (protectedAt P φ on t) j m a v
  rw [e,h] at eq
  exact (Bool.and_eq_true _ _).mp eq.symm |>.2

theorem grows : Horn.grows (duty P φ on) (rows P) := by
  intro r _ s no
  unfold duty at no ⊢
  cases e : decodeTrialBits (k:=2) P.w P.state r with
  | none => rw [e] at no;exact (no trivial).elim
  | some z =>
    rw [e] at no
    cases z with
    | forbid => exact (no trivial).elim
    | initial a =>
      simp only [demand,read] at no ⊢
      push Not at no
      exact ⟨_,no.2,fun t _ h => h no.1⟩
    | closure j m a v =>
      simp only [demand,read] at no ⊢
      push Not at no
      exact ⟨_,no.2.2,fun t le h => h no.1 (past P φ on le no.2.1)⟩

theorem seed (s : Finset α) (a : Loc) :
    checkAt P φ on s (.initial a) ↔ (distinctB a=true →
      protectedAt P φ on s 0 (viewMeta P.cfg) a (initial P a)=true) := by
  simp only [checkAt,testTrial]
  by_cases q : distinctB a=true <;> simp [q]
  rfl

theorem keep (s : Finset α) (j : ℕ) (m : Meta P.D.toTM.Q) (a : Loc) (v : Old) :
    checkAt P φ on s (.closure j m a v) ↔ (active P j m a v →
      prior (protectedAt P φ on s) j m a v=true →
      protectedAt P φ on s (j+1) (after P m v) a (contents P m a v)=true) := by
  simp only [checkAt,testTrial]
  constructor
  · intro h u w
    split at h
    · split at h
      · exact h
      · rename_i no;exact (no w).elim
    · rename_i no;exact (no u).elim
  · intro h
    split
    · rename_i t
      split
      · rename_i p;exact h t p
      · rfl
    · rfl

theorem ban (s : Finset α) (j : ℕ) (m : Meta P.D.toTM.Q) (a : Loc) (v : Ink) :
    checkAt P φ on s (.forbid j m a v) ↔
      (bad P j m a v → protectedAt P φ on s j m a v≠true) := by
  simp only [checkAt,testTrial]
  constructor
  · intro h u t
    split at h
    · rw [t] at h;contradiction
    · rename_i no;exact no u
  · intro h
    split
    · rename_i g
      rw [Bool.eq_false_iff.mpr (h g)];rfl
    · rfl

theorem paid_head {r : Bits} {s : Finset α}
    (h : passes P φ on r s) : duty P φ on r s := by
  unfold passes testTrialBits at h
  unfold duty
  cases z : decodeTrialBits (k:=2) P.w P.state r with
  | none => trivial
  | some z' =>
    rw [z] at h
    cases z' with
    | initial a => exact fun e => ((late_iff _ _ _ _ _ _).mp ((seed P φ on s a).mp h e)).1
    | closure t m a v => exact fun e g =>
        ((late_iff _ _ _ _ _ _).mp ((keep P φ on s t m a v).mp h e g)).1
    | forbid => trivial

/-- Smaller valuations inherit the absence of forbidden effects.
The positive head is supplied by the smaller valuation itself. -/
theorem descend {s t : Finset α} (le : s⊆t) (r : Bits)
    (h : passes P φ on r t) (small : duty P φ on r s) : passes P φ on r s := by
  unfold passes testTrialBits at h ⊢
  unfold duty at small
  cases z : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z' =>
    rw [z] at h small
    cases z' with
    | initial a =>
      apply (seed P φ on s a).mpr
      intro valid
      exact (late_iff _ _ _ _ _ _).mpr ⟨small valid,
        ((late_iff _ _ _ _ _ _).mp ((seed P φ on t a).mp h valid)).2⟩
    | closure j m a v =>
      apply (keep P φ on s j m a v).mpr
      intro live p
      exact (late_iff _ _ _ _ _ _).mpr ⟨small live p,
        ((late_iff _ _ _ _ _ _).mp ((keep P φ on t j m a v).mp h live (past P φ on le p))).2⟩
    | forbid j m a v =>
      exact (ban P φ on s j m a v).mpr fun q e =>
        (ban P φ on t j m a v).mp h q (larger P φ on le e)

theorem exchange [Fintype α] :
    ∃ (S : Finset Bits) (a : Finset α),
      Horn.core (duty P φ on) (rows P) S a ∧ S.card≤Fintype.card α ∧
      (total P φ on ↔ ∀ r∈rows P, ∃ b, Horn.obey (duty P φ on) S b ∧ passes P φ on r b) := by
  obtain ⟨S,a,k⟩ := Horn.least (grows P φ on)
  refine ⟨S,a,k,k.1.2.1.trans (Finset.card_le_univ _),?_⟩
  constructor
  · rintro ⟨s,ok⟩ r h
    exact ⟨s,fun _ t => paid_head _ _ _ (ok _ (k.1.1 _ t)),ok r h⟩
  · intro all
    refine ⟨a,fun r hr => ?_⟩
    obtain ⟨b,v,u⟩ := all r hr
    exact descend P φ on (k.1.2.2 _ v) _ u (k.2 _ hr)

theorem helly [Fintype α] :
    total P φ on ↔ Horn.samples (passes P φ on) (rows P) (Fintype.card α+1) := by
  constructor
  · rintro ⟨a,h⟩ S v _
    exact ⟨a,fun _ m => h _ (v _ m)⟩
  · intro all
    obtain ⟨S,_,core,l,iff⟩ := exchange P φ on
    apply iff.mpr
    intro r hr
    have valid : ∀ z ∈ insert r S, z∈rows P := fun z t =>
      (Finset.mem_insert.mp t).elim (fun h => h.symm ▸ hr) (core.1.1 _)
    obtain ⟨b,h⟩ := all (insert r S) valid ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ l))
    exact ⟨b,fun _ u => paid_head _ _ _ (h _ (Finset.mem_insert_of_mem u)),
      h _ (Finset.mem_insert_self _ _)⟩

end
end CoastlineQ.Quant.Staged
#print axioms CoastlineQ.Quant.Staged.exchange
#print axioms CoastlineQ.Quant.Staged.helly
