import GermSquare
import PolicyGrid

/-! # Transport of contextual support through a rewrite

This works for a pair or an entire observation fiber. An arbitrary choice
of new context-dependent answers need not come from a policy. A law carries
an obstruction, not the existence of a first obstruction at unbounded levels.
-/
namespace ContextLaw
open PNP LivePairs LiveFork DescentLaw MagicGrid ForkCover GermSquare OnePoint
open scoped Classical
noncomputable section

variable {Y Z : Type}

def fiber (S : Set Query) (W : Query → Y) (a : Y) : Set Query :=
  {q | q ∈ S ∧ W q = a}

theorem obstruction_iff (S : Set Query) (W : Query → Y) :
    (∃ a, strong (common (fiber S W a))) ↔ ¬ Solves S W := by
  rw [← clash_iff]
  constructor
  · rintro ⟨a,h⟩
    have m := (obstruction _).mp h
    obtain ⟨x,⟨hx,ex⟩,l⟩ := m false
    obtain ⟨y,⟨hy,ey⟩,r⟩ := m true
    exact ⟨x,hx,y,hy,l,r,ex.trans ey.symm⟩
  · rintro ⟨x,hx,y,hy,l,r,e⟩
    refine ⟨W x,(obstruction _).mpr ?_⟩
    intro b
    cases b
    · exact ⟨x,⟨hx,rfl⟩,l⟩
    · exact ⟨y,⟨hy,e.symm⟩,r⟩

/-- It suffices to carry one marked fiber to one fiber of the new report,
not to satisfy a universal property outside this domain. -/
theorem carry {S T : Set Query} {W : Query → Y} {V : Query → Z} {E : Query → Query}
    (law : Law S W V E) (land : Set.MapsTo E S T) (a : Y)
    (source : strong (common (fiber S W a))) :
    ∃ z, strong (common (fiber T V z)) ∧ ∀ x ∈ fiber S W a, V (E x) = z := by
  have h := (obstruction _).mp source
  obtain ⟨p,⟨hp,ep⟩,_⟩ := h false
  have localD : ∀ x ∈ fiber S W a, V (E x) = V (E p) :=
    fun x hx => law.fibers x hx.1 p hp (hx.2.trans ep.symm)
  refine ⟨V (E p),(obstruction _).mpr ?_,localD⟩
  intro b
  obtain ⟨x,hx,f⟩ := h b
  exact ⟨E x,⟨land hx.1,localD x hx⟩,law.keeps _ hx.1 b f⟩

/-- The obstruction can survive a split only within a child retaining both
phases. A test need not be evaluated on hidden witness variables. -/
theorem split {S : Set Query} (R : Query → Y) :
    (∃ a, strong (common (fiber S R a))) ↔
    ∃ p ∈ S, ∃ q ∈ S, Forced p false ∧ Forced q true ∧ R p = R q :=
  (obstruction_iff S R).trans (clash_iff S R).symm

theorem level (k : ℕ) :
    (∃ a, strong (common (fiber Set.univ (view k) a))) ↔
      ¬ ∃ F, PolicyGrid.coherent F ∧ PolicyGrid.works Set.univ (view k) F := by
  rw [obstruction_iff, PolicyGrid.policy]

/-- The point-first and level-first orders give the same obstruction.
Only locations may vary; the six contexts do not vary with the level. -/
theorem compact : (∀ k, ∃ a, strong (common (fiber Set.univ (view k) a))) ↔
    ∃ z, strong (germ z) := by
  rw [← GermSquare.criterion,PolicyGrid.full]
  simp only [level,not_exists]
end
end ContextLaw
