import OnePoint
import UniversalDirection

/-! # A coupled limit keeps the same board and all private side conditions

Two separate closures need not preserve pairwise constraints. Instead take
one closure of the admissible PAIRS, and ask if it hits the diagonal.
-/
namespace JointLimit
open PNP Filter Topology LivePairs OnePoint

def both (p : Pair) : Point × Point := (profile p.1,profile p.2)

def Contact (D : Set Pair) := ∃ z : Point, (z,z) ∈ closure (both '' D)

theorem paired_limit (D : Set Pair) : Contact D ↔ ∀ k, ∃ p ∈ D, same k p := by
  constructor
  · rintro ⟨z,hz⟩ k
    have ev : Continuous (fun w : Point => w k) := continuous_apply k
    have op : IsOpen {w : Point | w k = z k} := (isOpen_discrete ({z k} : Set ℕ)).preimage ev
    obtain ⟨_,⟨h₁,h₂⟩,p,hp,rfl⟩ := mem_closure_iff.mp hz _ (op.prod op) ⟨rfl,rfl⟩
    exact ⟨p,hp,(entry_eq k _ _).mp (Eq.trans h₁ (Eq.symm h₂))⟩
  · intro h
    choose p hp eq using h
    obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    have stable (k : ℕ) : ∃ b ∈ Set.range (entry k), ∀ᶠ i in U, entry k (p i).1 = b := by
      refine (Ultrafilter.eventually_exists_mem_iff (f := U)
        (P := fun b i => entry k (p i).1 = b) (OnePoint.finite k)).mp ?_
      exact Eventually.of_forall fun i => ⟨_,⟨(p i).1,rfl⟩,rfl⟩
    choose z _ hz using stable
    have l : Tendsto (fun i => profile (p i).1) U (𝓝 z) := by
      exact tendsto_pi_nhds.mpr (fun k => tendsto_nhds_of_eventually_eq (hz k))
    have r : Tendsto (fun i => profile (p i).2) U (𝓝 z) := by
      apply tendsto_pi_nhds.mpr
      intro k
      apply (l.apply_nhds k).congr'
      refine ((eventually_ge_atTop k).filter_mono hU).mono (fun i le => ?_)
      exact (entry_eq k _ _).mpr (lower le (eq i))
    refine ⟨z,mem_closure_of_tendsto (l.prodMk_nhds r) ?_⟩
    exact Eventually.of_forall fun i => ⟨p i,hp i,rfl⟩

/-- A particular restricted construction is enough, provided each pair
is sound and the joint closure meets the diagonal. -/
theorem enough {D : Set Pair} (sound : ∀ p ∈ D, opp p) (h : Contact D) :
    ArithmeticTransfer.SourceTransfer := by
  apply levels.mpr
  intro k
  obtain ⟨p,hp,eq⟩ := (paired_limit D).mp h k
  exact ⟨p,sound p hp,eq⟩

theorem native : Contact {p | opp p} ↔ ArithmeticTransfer.SourceTransfer := by
  rw [paired_limit,levels]
  rfl

/-- The generalized difference is built from the same admissible pairs.
It simultaneously kills all actual fixed-level tables and reads a true one. -/
theorem common_direction {D : Set Pair} (sound : ∀ p ∈ D, opp p) (h : Contact D) :
    ∃ U : Ultrafilter Pair, D ∈ U ∧ Paired U ∧ UniversalDirection.gap (OneDirection.delta U) := by
  choose p hp eq using (paired_limit D).mp h
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have valid : Paired (U.map p) := by
    constructor
    · change ∀ᶠ i in (U : Filter ℕ), opp (p i)
      exact Eventually.of_forall fun i => sound _ (hp i)
    · intro k
      change ∀ᶠ i in (U : Filter ℕ), same k (p i)
      exact ((eventually_ge_atTop k).filter_mono hU).mono (fun i le => lower le (eq i))
  refine ⟨U.map p,?_,valid,UniversalDirection.direction_of_pair valid⟩
  change ∀ᶠ i in (U : Filter ℕ), p i ∈ D
  exact Eventually.of_forall hp
end JointLimit
