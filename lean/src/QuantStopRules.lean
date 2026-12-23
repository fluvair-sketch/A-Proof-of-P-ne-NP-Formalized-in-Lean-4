import QuantCombine

/-! Only the last edge into the halt state is protected. Earlier
output ONEs can occur, and other output cells stay unrestricted.
The old premises use the unmodified reader on all nonhalted states. -/
namespace CoastlineQ.Quant.Stop
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open NativeJoin (prior Loc Old)
open scoped Classical
noncomputable section
variable {α : Type}

def exits (M : TM 1) : Finset (QuantOrigin.Key M) :=
  (Groups.possible M).filter fun k => (M.δ k.1 k.2.1 (fun _ => k.2.2.1) k.2.2.2).1=M.qhalt

theorem size (M : TM 1) : (exits M).card≤64*(Fintype.card M.Q-1) := by
  apply (Finset.card_filter_le _ _).trans
  have letters : Fintype.card (Γ × Γ × Γ)=64 := by
    rw [Fintype.card_prod,Fintype.card_prod,show Fintype.card Γ=4 by decide]
  rw [Groups.possible,Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Finset.card_univ,letters,Nat.mul_comm]

variable (P : Packet) (φ : Bits → α)
def safeStart := P.cfg.state=P.D.toTM.qhalt → ∀ a : Loc, distinctB a=true →
  dangerB a (Staged.initial P a)=false

def last (H : BoolInv 2 P.D.toTM.Q) : BoolInv 2 P.D.toTM.Q :=
  fun t m a v => if m.state=P.D.toTM.qhalt then !(dangerB a v) else H t m a v

def wired (s : Finset α) := last P (reader P φ s)

def interior (r : Bits) : Prop :=
  match decodeTrialBits (k:=2) P.w P.state r with
  | some (.initial _) => P.cfg.state≠P.D.toTM.qhalt
  | some (.closure _ m _ v) => (Staged.after P m v).state≠P.D.toTM.qhalt
  | _ => False
def positive := {r | r∈rows P ∧ interior P r}
def inductiveOn (s : Finset α) := ∀ r∈positive P, yes P φ r s
def valid (s : Finset α) :=
  ∀ r∈rows P, testTrialBits P.D.toTM P.cfg P.d P.w P.state (wired P φ s) r=true

def fires (j : ℕ) (m : Meta P.D.toTM.Q) (a : Loc) (v : Old) :=
  (∃ r∈rows P, decodeTrialBits (k:=2) P.w P.state r=some (.closure j m a v)) ∧
    Staged.active P j m a v ∧ (Staged.after P m v).state=P.D.toTM.qhalt

def blocks (s : Finset α) (i : QuantOrigin.Key P.D.toTM) :=
  ∀ j m a v, fires P j m a v → Staged.key P m v=i →
     prior (reader P φ s) j m a v=true → dangerB a (Staged.contents P m a v)=false
def good (s : Finset α) (i : QuantOrigin.Key P.D.toTM) :=
  inductiveOn P φ s ∧ blocks P φ s i

theorem exit_key {j : ℕ} {m : Meta P.D.toTM.Q} {a : Loc} {v : Old}
    (step : fires P j m a v) : Staged.key P m v∈exits P.D.toTM := by
  refine Finset.mem_filter.mpr ⟨?_,step.2.2⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨step.2.1.2.1,Finset.mem_univ _⟩,
    Finset.mem_univ _⟩

theorem grows : Horn.grows (yes P φ) (positive P) := by
  intro r h a
  apply CoastlineQ.Quant.grows P φ r ⟨h.1,?_⟩ a
  have q := h.2
  unfold interior at q
  unfold negative
  cases e : decodeTrialBits (k:=2) P.w P.state r with
  | none => simp
  | some z =>
    rw [e] at q
    cases z with
    | forbid => exact q.elim
    | _ => simp

private theorem initialRule (H : BoolInv 2 P.D.toTM.Q) (a : Loc) :
    testTrial P.D.toTM P.cfg P.d H (.initial a)=true ↔
      (distinctB a=true → H 0 (viewMeta P.cfg) a (Staged.initial P a)=true) := by
  rw [testTrial]
  by_cases g : distinctB a=true <;> simp [g]
  rfl

theorem transition (H : BoolInv 2 P.D.toTM.Q) (j : ℕ) (m : Meta P.D.toTM.Q)
    (a : Loc) (v : Old) :
    testTrial P.D.toTM P.cfg P.d H (.closure j m a v)=true ↔
      (Staged.active P j m a v → prior H j m a v=true →
        H (j+1) (Staged.after P m v) a (Staged.contents P m a v)=true) := by
  simp only [testTrial]
  constructor
  · intro ok g p
    split at ok
    · split at ok
      · exact ok
      · rename_i h;exact (h p).elim
    · rename_i h;exact (h g).elim
  · intro h
    split
    · rename_i g
      split
      · rename_i a;exact h g a
      · rfl
    · rfl

theorem old (H : BoolInv 2 P.D.toTM.Q) {m : Meta P.D.toTM.Q} (go : m.state≠P.D.toTM.qhalt)
    (j : ℕ) (a : Loc) (v : Old) :
    prior (last P H) j m a v=prior H j m a v := by
  simp only [prior,last,ite_eq_right go]

theorem same (H : BoolInv 2 P.D.toTM.Q) {r : Bits} (h : interior P r) :
    testTrialBits P.D.toTM P.cfg P.d P.w P.state (last P H) r=true ↔
    testTrialBits P.D.toTM P.cfg P.d P.w P.state H r=true := by
  unfold testTrialBits
  unfold interior at h
  cases e : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    rw [e] at h
    cases z with
    | forbid => exact h.elim
    | initial a =>
      have g : (viewMeta P.cfg).state≠P.D.toTM.qhalt := h
      rw [initialRule,initialRule]
      simp only [last,ite_eq_right g]
    | closure j m a v =>
      have before : (Staged.after P m v).state≠P.D.toTM.qhalt := h
      rw [transition,transition]
      apply forall_congr'
      intro rule
      rw [old P _ rule.2.1,last,ite_eq_right before]

theorem sound {s : Finset α} (h : valid P φ s) :
    inductiveOn P φ s ∧ ∀ i∈exits P.D.toTM, blocks P φ s i := by
  refine ⟨fun r m => (same P _ m.2).mp (h r m.1),?_⟩
  intro i _ j m a v step _ prev
  obtain ⟨⟨r,l,dec⟩,act,stop⟩ := step
  have ok := h r l
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec] at ok
  have old' := (old P (reader P φ s) act.2.1 j a v).trans prev
  have top := (transition P _ j m a v).mp ok act old'
  rw [wired,last,ite_eq_left stop] at top
  simpa using top

theorem whole {s : Finset α} (beginning : safeStart P)
    (inside : inductiveOn P φ s) (endings : ∀ i∈exits P.D.toTM, blocks P φ s i) :
    valid P φ s := by
  intro r l
  by_cases internal : interior P r
  · exact (same P _ internal).mpr (inside _ ⟨l,internal⟩)
  unfold testTrialBits
  unfold interior at internal
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    rw [dec] at internal
    cases z with
    | initial a =>
      have stop : P.cfg.state=P.D.toTM.qhalt := Classical.byContradiction internal
      apply (initialRule _ _ _).mpr
      intro good
      rw [wired,last,ite_eq_left (show (viewMeta P.cfg).state=P.D.toTM.qhalt from stop),
        beginning stop _ good];rfl
    | closure j m a v =>
      have stop : (Staged.after P m v).state=P.D.toTM.qhalt := Classical.byContradiction internal
      apply (transition _ _ _ _ _ _).mpr
      intro live prior
      have step : fires P j m a v := ⟨⟨_,l,dec⟩,live,stop⟩
      have prev := (old P (reader P φ s) live.2.1 j a v).symm.trans prior
      have g := endings _ (exit_key _ step) j m a v step rfl prev
      rw [wired,last,ite_eq_left stop,g];rfl
    | forbid j m a v =>
      simp only [testTrial]
      split
      · rename_i fired
        rw [wired,last,ite_eq_left fired.2.1,fired.2.2.2];rfl
      · rfl

theorem iff_rules (s : Finset α) (b : safeStart P) :
    valid P φ s ↔ inductiveOn P φ s ∧ ∀ i∈exits P.D.toTM, blocks P φ s i :=
  ⟨sound _ _,fun e => whole _ _ b e.1 e.2⟩

end
end CoastlineQ.Quant.Stop
#print axioms CoastlineQ.Quant.Stop.iff_rules
#print axioms CoastlineQ.Quant.Stop.grows
