import OwnLocked

/-! The C03 pruning operation, restricted to a backwards region around
a single actual Lock. Facts are encoded queries, so that two raw fields
that print the same bits cannot be given different prices or answers. -/
namespace CoastlineQ.Own.Backward
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open scoped Classical
noncomputable section

variable {P : Packet} {A : Set Bits}
def view (P : Packet) (S : Set Bits) : BoolInv 2 P.D.toTM.Q :=
  fun t m a v => decide (query P.D P.w t m a v ∈ S)

def allowed (C : RawCircuit) : Set Bits := {z | Binary.observe C z = true}

theorem see (P : Packet) (S : Set Bits) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink) :
    view P S t m a v = true ↔ query P.D P.w t m a v ∈ S := decide_eq_true_iff

theorem encoded (P : Packet) (C : RawCircuit) : view P (allowed C) = inv P C := by
  funext t m a v
  exact Bool.eq_iff_iff.mpr (see P _ t m a v)

/-- Actual initial and positive KEEP rows only. A support node uses
one row, and all the distinct ordered pairs of that very row. -/
inductive Forced (P : Packet) (S : Set Bits) : Bits → Prop
  | seed (r : Bits) (a : Addr) (ok : r ∈ Stop.positive P)
      (dec : decodeTrialBits (k:=2) P.w P.state r = some (.initial a))
      (dist : distinctB a = true) :
      Forced P S (query P.D P.w 0 (viewMeta P.cfg) a (Staged.initial P a))
  | step (r : Bits) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old)
      (ok : r ∈ Stop.positive P)
      (dec : decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v))
      (active : Staged.active P t m a v) (prev : prior (view P S) t m a v = true) :
      Forced P S (query P.D P.w (t+1) (Staged.after P m v) a (Staged.contents P m a v))

def layer (P : Packet) (A : Set Bits) : ℕ → Set Bits
  | 0 => A
  | k+1 => {z | Forced P (layer P A k) z}

theorem closure (P : Packet) (S : Set Bits) :
    closed P (view P S) ↔ ∀ z, Forced P S z → z ∈ S := by
  constructor
  · intro c z h
    cases h with
    | seed r a ok dec dist =>
      have e := c r ok
      rw [testTrialBits,dec] at e
      simp only [testTrial,ite_eq_left dist] at e
      exact (see P S _ _ _ _).mp e
    | step r t m a v ok dec active prev =>
      have e := c r ok
      rw [testTrialBits,dec] at e
      exact (see P S _ _ _ _).mp ((Stop.transition _ _ _ _ _ _).mp e active prev)
  intro h r ok
  have interior := ok.2
  unfold Stop.interior at interior
  rw [testTrialBits]
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    rw [dec] at interior
    cases z with
    | forbid => exact interior.elim
    | initial a =>
      simp only [testTrial]
      split
      · rename_i dist
        exact (see P S _ _ _ _).mpr (h _ (.seed r a ok dec dist))
      · rfl
    | closure t m a v =>
      apply (Stop.transition _ _ _ _ _ _).mpr
      intro act prev
      exact (see P S _ _ _ _).mpr (h _ (.step r t m a v ok dec act prev))

/-- Locality is needed only on active rows supported by the base.
Allowing extra selectors in a region is harmless. -/
def follows (P : Packet) (A : Set Bits) (R : ℕ → Bits → Prop) :=
  ∀ k r t (m : Meta P.D.toTM.Q) (a : Addr) (v : Old), r ∈ Stop.positive P →
    decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v) →
    Staged.active P t m a v → prior (view P A) t m a v = true →
    R (k+1) (query P.D P.w (t+1) (Staged.after P m v) a (Staged.contents P m a v)) →
    ∀ f : Fin 2 → Fin 2 ⊕ Bool, distinctB (fun i => extendAddr m a (f i)) = true →
      R k (query P.D P.w t m (fun i => extendAddr m a (f i)) (fun i => v (f i)))

def trim (P : Packet) (A : Set Bits) (R : ℕ → Bits → Prop) (h : ℕ) : Set Bits :=
  {z | z ∈ A ∧ ∀ k ≤ h, R k z → z ∈ layer P A k}

private theorem lift {S T : Set Bits} {t : ℕ} {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
    (old : prior (view P S) t m a v = true)
    (step : ∀ f : Fin 2 → Fin 2 ⊕ Bool, distinctB (fun i => extendAddr m a (f i)) = true →
      let z := query P.D P.w t m (fun i => extendAddr m a (f i)) (fun i => v (f i))
      z ∈ S → z ∈ T) : prior (view P T) t m a v = true := by
  rw [prior,testAllKeep_iff] at old ⊢
  intro f mem
  have e := old f mem
  dsimp only at e ⊢
  split
  · rename_i dist
    rw [ite_eq_left dist] at e
    exact (see P T _ _ _ _).mpr (step _ dist ((see P S _ _ _ _).mp e))
  · rfl

theorem stable {R : ℕ → Bits → Prop} (h : ℕ)
    (base : closed P (view P A)) (loc : follows P A R) :
    closed P (view P (trim P A R h)) := by
  apply (closure _ _).mpr
  intro z row
  cases row with
  | seed r a ok dec dist =>
    have start := (closure P A).mp base _ (.seed r a ok dec dist)
    refine ⟨start,?_⟩
    intro k _ _
    cases k with
    | zero => exact start
    | succ k => exact Forced.seed r a ok dec dist
  | step r t m a v ok dec act prev =>
    have all : prior (view P A) t m a v = true := lift prev (fun _ _ m => m.1)
    have keep := (closure P A).mp base _ (.step r t m a v ok dec act all)
    refine ⟨keep,?_⟩
    intro k bound near
    cases k with
    | zero => exact keep
    | succ k =>
      have back := loc k r t m a v ok dec act all near
      exact Forced.step r t m a v ok dec act
        (lift prev (fun f dist mem => mem.2 k (by omega) (back f dist)))

/-- A locked ticket has a local support of depth h, or implementing
this one localized deletion exceeds the actual paid price. -/
theorem support_or_price {j : ℕ} {M : TM j} {x : Qualified M} {τ B h : ℕ}
    {C G : RawCircuit} {R : ℕ → Bits → Prop}
    (held : Lock M x τ B) (base : candidate (packet M x) C)
    (loc : follows (packet M x) (allowed C) R) (root : R h (Time.word M (length M x) τ))
    (wf : G.WellFormed (width (packet M x).w))
    (impl : ∀ z : Bits, z.length = width (packet M x).w →
      (z ∈ allowed G ↔ z ∈ trim (packet M x) (allowed C) R h)) :
    Time.word M (length M x) τ ∈ layer (packet M x) (allowed C) h ∨
      B < penalty (length M x) G.encode.length := by
  by_cases q : penalty (length M x) G.encode.length ≤ B
  · have realizes : inv (packet M x) G =
        view (packet M x) (trim (packet M x) (allowed C) R h) := by
      rw [←encoded]
      funext t m a v
      apply Bool.eq_iff_iff.mpr
      rw [see,see]
      exact impl _ (fixed (raw:=(packet M x).D) (w:=(packet M x).w) (t:=t) m a v)
    have valid := stable h (by rw [encoded]; exact base.2) loc
    rw [←realizes] at valid
    have hit := held.pair G ⟨wf,valid⟩ q
    have len : (Time.word M (length M x) τ).length = width (packet M x).w := by
      rw [Size.clock]
      exact fixed _ _ _
    exact .inl (((impl _ len).mp hit).2 h le_rfl root)
  · exact .inr (lt_of_not_ge q)


/-- Unlike support_or_price, this is on every sufficiently long
qualified original packet. No label, fixed external time, auxiliary
language or global correctness hypothesis is needed. Cover only the
late false tickets actually admitted by the original circuit. -/
theorem late_support {j : ℕ} (M : TM j) (norm : Reset.marked M) :
    ∃ N, ∀ x : Qualified M, N ≤ length M x →
    ∀ (h : ℕ) (C G : RawCircuit) (R : ℕ → Bits → Prop),
    candidate (packet M x) C →
    follows (packet M x) (allowed C) R →
    (∀ t, Time.late M x t → Time.word M (length M x) t ∈ allowed C →
      R h (Time.word M (length M x) t)) →
    G.WellFormed (width (packet M x).w) →
    (∀ z : Bits, z.length = width (packet M x).w →
      (z ∈ allowed G ↔ z ∈ trim (packet M x) (allowed C) R h)) →
    (∃ t, Time.late M x t ∧
      ¬ActualTraceInv (machine M).toTM (packet M x).cfg t
        (Park.header M) (high (verdictAddr j)) ink ∧
      Time.word M (length M x) t ∈ allowed C ∧
      Time.word M (length M x) t ∈ layer (packet M x) (allowed C) h) ∨
    Size.width (length M x) < 32*tally G := by
  obtain ⟨N,force⟩ := Time.together_late M norm
  refine ⟨N,?_⟩
  intro x big h C G R base loc cover wf impl
  by_cases bound : 32*tally G ≤ Size.width (length M x)
  · left
    have realizes : inv (packet M x) G =
        view (packet M x) (trim (packet M x) (allowed C) R h) := by
      rw [←encoded]
      funext t m a v
      apply Bool.eq_iff_iff.mpr
      rw [see,see]
      exact impl _ (fixed (raw:=(packet M x).D) (w:=(packet M x).w) (t:=t) m a v)
    have valid := stable h (by rw [encoded]; exact base.2) loc
    rw [←realizes] at valid
    have small : Time.small M x ({()} : Finset Unit) (fun _ => G) :=
      ⟨fun _ _ => ⟨wf,valid⟩,by simpa using bound⟩
    obtain ⟨t,late,bad,hit⟩ := force x big Unit _ _ small
    have len : (Time.word M (length M x) t).length = width (packet M x).w := by
      rw [Size.clock]
      exact fixed _ _ _
    have mem := (impl _ len).mp (hit () (by simp))
    exact ⟨t,late,bad,mem.1,mem.2 h le_rfl (cover t late mem.1)⟩
  · exact .inr (lt_of_not_ge bound)

end
end CoastlineQ.Own.Backward
#print axioms CoastlineQ.Own.Backward.closure
#print axioms CoastlineQ.Own.Backward.stable
#print axioms CoastlineQ.Own.Backward.support_or_price
#print axioms CoastlineQ.Own.Backward.late_support
