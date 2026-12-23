import LiveEnergy
import Frame

/-!
# Conditional endpoint of the Walsh / last-repair join

Every theorem here retains the existential board or strict inequality
needed to reach R1. In particular, the trace theorem does not supply the
index alignment. The checks do not import the open separation statement.
-/
namespace WalshEndpoint
open GateSelf WalshCube TraceSum FiberEnergy JoinedMenu LiveEnergy AcrossBoards
open PNP LivePairs PivotFiber LastSplit
open PNP.TriangleSimulation (Probe inventory)
open scoped Classical
noncomputable section

/-- Conditions known before assuming that the last probe succeeds. -/
structure Candidate (k : ℕ) (s : List Probe) (t : Probe) : Prop where
  positive : 0 < k
  sub : s ⊆ inventory k
  legal : t ∈ inventory k
  fresh : t.degree = k ∨ t.size = k
  witness : mixed (k-1) s

theorem prior {k : ℕ} {s : List Probe} {t : Probe} (h : Last k s t) : Candidate k s t :=
  ⟨h.positive,h.sub,h.legal,h.fresh,h.witness⟩

/-- The old conflict, the new repair, and the low-energy directions coexist
under the hypothesis of collapse. On every realized board all active indices
must be protected; across boards even leaky test directions satisfy a floor. -/
theorem constraints (he : Complexity.P = Complexity.NP) :
    ∃ k s t, Candidate k s t ∧ Last k s t ∧ ¬ Suffices (before k s) ∧
    (∀ (r : ℕ) (q : Board r) (A : Finset (Vec r)), Realizes q A →
      ∀ u ∈ A, u ≠ 0 → 1 ≤ ((mass A : ℚ)-1)*energy (observe (after k s t) q) u) ∧
    (∀ (r : ℕ) (q : Family r), Actual q →
      Fintype.card (Vec r) ≤ rho q (before k s) * rho q (single t)) ∧
    (∀ (r : ℕ) (q : Family r), Actual q → ∀ z, Frame.norm z ≤ Frame.budget (seen q (after k s t)) z) ∧
    (∀ (r : ℕ) (q : Board r) (u : Vec r), Fits q u →
      (classes (observe (after k s t) q)).card < Fintype.card (Vec r) →
      ∃ w, w ≠ 0 ∧ energy (observe (after k s t) q) w < 1 ∧ w ≠ u) := by
  obtain ⟨k,s,t,h⟩ := one_critical_step he
  refine ⟨k,s,t,prior h,h,invisible_before h,?_,?_,?_,?_⟩
  · exact fun _ _ _ real _ hu hn => last_floor h real hu hn
  · exact fun _ _ a => critical_rank a h
  · exact fun _ _ a z => Frame.critical h a z
  · intro r q u real few
    obtain ⟨w,hw,e⟩ := room _ _ few
    refine ⟨w,hw,e,?_⟩
    rintro rfl
    exact e.ne (protected_last h real)

/-- Each clause is a separate possible attack on the same prospective repair.
Each right-hand side is tested on inputs compiled before measuring it. -/
def Defeat (k : ℕ) (s : List Probe) (t : Probe) : Prop :=
  (∃ (r : ℕ) (q : Board r) (A : Finset (Vec r)) (u : Vec r) (m : ℕ),
    Realizes q A ∧ u ∈ A ∧ u ≠ 0 ∧ mass A ≤ m ∧
    ((m : ℚ)-1)*energy (observe (after k s t) q) u < 1) ∨
  (∃ (r : ℕ) (q : Family r), Actual q ∧
    rho q (before k s) * rho q (single t) < Fintype.card (Vec r)) ∨
  (∃ (r : ℕ) (q : Family r) (z : Vec r → ℚ), Actual q ∧
    Frame.budget (seen q (after k s t)) z < Frame.norm z)

theorem excludes_last {k : ℕ} {s : List Probe} {t : Probe} (hit : Defeat k s t) :
    ¬ Last k s t := by
  intro h
  rcases hit with ⟨_,_,_,_,_,real,hu,ne,bound,low⟩ | ⟨_,_,a,low⟩ | ⟨_,_,z,a,low⟩
  · exact no_repair _ _ _ real hu ne bound low h
  · exact (not_le_of_gt low) (critical_rank a h)
  · exact (not_le_of_gt low) (Frame.critical h a z)

theorem if_defeated (hit : ∀ k s t, Candidate k s t → Defeat k s t) :
    ArithmeticTransfer.SourceTransfer ∧ (∃ z, OnePoint.Exceptional z) ∧ Complexity.P ≠ Complexity.NP := by
  have src : ArithmeticTransfer.SourceTransfer := by
    apply no_final_repair.mpr
    rintro ⟨k,s,t,h⟩
    exact excludes_last (hit k s t (prior h)) h
  exact ⟨src,OnePoint.one_point.mp src,ArithmeticTransfer.separation_of_transfer src⟩

/-- Full-level version. Here the selected boards must beat the first
separating level of a hardest real pair; no restricted menu is substituted. -/
theorem if_crossed (h : ∀ a : Seed.State, Hardest a →
    ∃ (r : ℕ) (q : Family r) (z : Vec r → ℚ), Actual q ∧
      Frame.budget (seen q (view (Seed.splitAt a))) z < Frame.norm z) :
    ArithmeticTransfer.SourceTransfer := by
  apply no_last.mpr
  rintro ⟨a,hard⟩
  obtain ⟨_,_,z,real,low⟩ := h a hard
  obtain ⟨b,step⟩ := Frame.advance a real z low
  exact Nat.not_lt_of_le (hard b) ((Seed.beats_iff _ _).mp step)
end
end WalshEndpoint
