import ReplayTime

/-! # The observation-axis commutator for any finite exhaustion

`Board` exhausts the actual finite queries, not a truncated observation
class. The order with k inside always gives zero. The other order detects
an opposed pair, equivalently an unbounded fair stream. No rate is assumed.
-/
namespace CarrierOrder
open LivePairs Filter ObservationAxis FullExterior
open scoped Classical
noncomputable section

structure Board where
  rows : ℕ → Finset Query
  covers : ∀ q : Query, ∀ᶠ n in atTop, q ∈ rows n

def onBoard (B : Board) (n k : ℕ) := direction (↑(B.rows n)) (view k)

theorem expires (B : Board) (n : ℕ) : ∀ᶠ k in atTop, ¬onBoard B n k :=
  eventually_atTop.mpr (every_old_board (B.rows n))

theorem grows (B : Board) (k : ℕ) :
    ∀ᶠ n in atTop, onBoard B n k ↔ direction Set.univ (view k) := by
  by_cases ok : direction Set.univ (view k)
  · obtain ⟨x,_,y,_,a,b,e⟩ := (dual _ _).mp ok
    exact ((B.covers x).and (B.covers y)).mono fun _ g => iff_of_true
      ((dual _ _).mpr ⟨x,g.1,y,g.2,a,b,e⟩) ok
  · refine Eventually.of_forall fun n => iff_of_false ?_ ok
    intro d
    obtain ⟨x,_,y,_,a,b,e⟩ := (dual _ _).mp d
    exact ok ((dual _ _).mpr ⟨x,trivial,y,trivial,a,b,e⟩)

def away (B : Board) := ∀ᶠ n in atTop, ∀ᶠ k in atTop, onBoard B n k
def renew (B : Board) := ∀ᶠ k in atTop, ∀ᶠ n in atTop, onBoard B n k

theorem zero (B : Board) : ¬away B := by
  intro h;obtain ⟨n,e⟩ := h.exists
  obtain ⟨_,a,b⟩ := (e.and (expires B n)).exists;exact b a

theorem difference (B : Board) : renew B ∧ ¬away B ↔ ∃ u v : Lift, opposed u v := by
  rw [← exchange]
  constructor
  · rintro ⟨late,_⟩ k
    obtain ⟨j,ge,available⟩ := ((eventually_ge_atTop k).and late).exists
    obtain ⟨_,d,link⟩ := (available.and (grows B j)).exists
    exact refine_only (fun _ _ _ _ e => lower ge e) (link.mp d)
  · intro each
    exact ⟨Eventually.of_forall fun k => (grows B k).mono fun _ a => a.mpr (each k),zero B⟩

theorem both_clocks (B : Board) {M : OneStream.Menus} (paid : OneStream.cofinal M) :
    (renew B ∧ ¬away B) ↔ ∃ u, TimeLimit.timeFirst M u ∧ ¬TimeLimit.spaceFirst M u := by
  rw [difference,DefectStream.unconditional_iff paid,DefectStream.opposite]

theorem fair (B : Board) {M : OneStream.Menus} {E : OneStream.Events}
    (ok : OneStream.Fair Set.univ M E) :
    (renew B ∧ ¬away B) ↔ ∀ n, (OneStream.tailSet E n).Nonempty := by
  rw [both_clocks B ok.paid,DefectStream.runs ok]
end
end CarrierOrder
