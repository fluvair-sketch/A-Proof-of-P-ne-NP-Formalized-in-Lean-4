import JoinedMenu
import WitnessBound

/-!
# From an arbitrary set of active indices to a native opposite pair

The first witness need not be unique. For any known nonzero active u, an
upper bound m on the size of the active span and (m-1) E_u < 1 suffice.
Crucially the observation and the certificate always refer to the same board.
-/
namespace LiveEnergy
open PNP LivePairs PivotFiber LastSplit GateSelf WalshCube TraceSum FiberEnergy
open JoinedMenu SpanDefect
open scoped Classical
noncomputable section
variable {Y : Type} {r k : ℕ} {s : List TriangleSimulation.Probe} {t : TriangleSimulation.Probe}

def Realizes (q : Board r) (A : Finset (Vec r)) := ∀ v b, yes (q v b) ↔ listens A v

def mass (A : Finset (Vec r)) : ℕ := Fintype.card (Submodule.span F (A : Set (Vec r)))

theorem native (A : Finset (Vec r)) :
    ∃ x, Realizes (fun v b => (x, NativeSelector.addr v b)) A := by
  obtain ⟨x,h⟩ := NativeSelector.compile A
  exact ⟨x,h⟩

theorem on_same_board {q : Board r} {A : Finset (Vec r)} (real : Realizes q A)
    (f : Query → Y) :
    0 < residual (observe f q) (shadow A) ↔
      ∃ v w, observe f q v = observe f q w ∧ ∀ b, opp (q v b,q w b) := by
  rw [SpanDefect.split_iff]
  constructor
  · rintro ⟨v,w,e,hv,hw⟩
    exact ⟨v,w,e,fun b => ⟨(real _ _).mpr hv,fun pos => hw ((real _ _).mp pos)⟩⟩
  · rintro ⟨v,w,e,h⟩
    exact ⟨v,w,e,(real _ _).mp (h false).1,fun l => (h false).2 ((real _ _).mpr l)⟩

theorem shadow_fixed {f : Query → Y} (ok : Suffices f) {q : Board r} {A : Finset (Vec r)}
    (real : Realizes q A) : ConstantOn (observe f q) (shadow A) := by
  intro v w e
  have h := (real v false).symm.trans ((ok _ _ (congrArg Prod.fst e)).trans (real w false))
  unfold shadow
  rw [or_kernel,or_kernel]
  simp only [h]

theorem compulsory {f : Query → Y} (ok : Suffices f) {q : Board r} {A : Finset (Vec r)}
    (real : Realizes q A) {u : Vec r} (hu : u ∈ A) (hn : u ≠ 0) :
    1 ≤ ((mass A : ℚ)-1) * energy (observe f q) u :=
  WitnessBound.necessary _ A u hu hn (shadow_fixed ok real)

theorem detector (W : Vec r → Y) (A : Finset (Vec r)) {u : Vec r} (hu : u ∈ A) (hn : u ≠ 0)
    {m : ℕ} (bound : mass A ≤ m) (low : ((m : ℚ)-1)*energy W u < 1) :
    0 < residual W (shadow A) := by
  have nonneg : 0 ≤ energy W u := div_nonneg (Finset.sum_nonneg fun _ _ =>
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  apply lt_of_le_of_ne (residual_nonneg W _)
  intro e
  have need := WitnessBound.necessary W A u hu hn ((exact_zero _ _).mp e.symm)
  have upper : ((mass A : ℚ) - 1) ≤ (m : ℚ) - 1 :=
    sub_le_sub_left_or_right (Nat.cast_le.mpr bound)
  exact (not_le_of_gt low) (need.trans (mul_le_mul_of_nonneg_right upper nonneg))
where
  sub_le_sub_left_or_right {a b : ℚ} (h : a ≤ b) : a-1 ≤ b-1 := by linarith

theorem actual_pair {q : Board r} {A : Finset (Vec r)} (real : Realizes q A)
    (f : Query → Y) {u : Vec r} (hu : u ∈ A) (hn : u ≠ 0) {m : ℕ} (bound : mass A ≤ m)
    (low : ((m : ℚ)-1)*energy (observe f q) u < 1) :
    ∃ v w, observe f q v = observe f q w ∧ ∀ b, opp (q v b,q w b) :=
  (on_same_board real f).mp (detector _ A hu hn bound low)

/-- Unlike an error of one candidate solver, this produces a renewal of
the actual full-level obstruction at the first level separating a. -/
theorem advance (a : Seed.State) {q : Board r} {A : Finset (Vec r)} (real : Realizes q A)
    {u : Vec r} (hu : u ∈ A) (hn : u ≠ 0) {m : ℕ} (bound : mass A ≤ m)
    (low : ((m : ℚ)-1)*energy (observe (view (Seed.splitAt a)) q) u < 1) :
    ∃ b : Seed.State, Seed.Beats a b := by
  obtain ⟨v,w,e,h⟩ := actual_pair real _ hu hn bound low
  exact ⟨⟨(q v false,q w false),h false⟩,congrArg Prod.fst e⟩

/-- An explicit obligation only at the conjectural last repair. -/
theorem last_floor (h : Last k s t) {q : Board r} {A : Finset (Vec r)}
    (real : Realizes q A) {u : Vec r} (hu : u ∈ A) (hn : u ≠ 0) :
    1 ≤ ((mass A : ℚ)-1)*energy (observe (after k s t) q) u :=
  compulsory (after_suffices h) real hu hn

/-- A strict deficit on this particular menu excludes it, not the entire
level by itself: a different subset of probes may still decode correctly. -/
theorem no_repair (k : ℕ) (s : List TriangleSimulation.Probe) (t : TriangleSimulation.Probe)
    {q : Board r} {A : Finset (Vec r)} (real : Realizes q A) {u : Vec r} (hu : u ∈ A)
    (hn : u ≠ 0) {m : ℕ} (bound : mass A ≤ m)
    (low : ((m : ℚ)-1)*energy (observe (after k s t) q) u < 1) : ¬ Last k s t := by
  intro h
  have positive := detector _ A hu hn bound low
  have zero := (exact_zero _ _).mpr (shadow_fixed (after_suffices h) real)
  exact positive.ne' zero
end
end LiveEnergy
