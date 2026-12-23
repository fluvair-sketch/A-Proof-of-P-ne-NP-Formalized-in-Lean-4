import LawEndpoint

/-! # When one observation can preserve the exact local difficulty

The rank here is the least full observation level sufficient for a correct
forced move. It is neither wall-clock time nor the number of paid gates.
No assumption of the existence of such a level on the whole language.
-/
namespace Difficulty
open PNP LivePairs LiveFork DescentLaw LevelLaw
open scoped Classical

def First (S : Set Query) (k : ℕ) :=
  Solves S (view k) ∧ ∀ j < k, ¬ Solves S (view j)

theorem higher {S : Set Query} {j k : ℕ} (le : j ≤ k) (solves : Solves S (view j)) :
    Solves S (view k) := by
  obtain ⟨d,h⟩ := solves
  obtain ⟨proj,ok⟩ := TriangleSimulation.signature_refines le
  refine ⟨d ∘ proj,fun x hx b f => ?_⟩
  exact (congrArg d (ok (FixedTests.packed x))).trans (h x hx b f)

/-- The branch is chosen after the observation, but it works against
all decoders and all lower levels simultaneously. -/
theorem retain {S : Set Query} {k m : ℕ} (first : First S k) (low : m < k)
    {I : Type} (label : Query → I) (visible : Descends S (view m) label) :
    ∃ i, First {q | q ∈ S ∧ label q = i} k := by
  obtain ⟨d,h⟩ := first.1
  have small : m ≤ k-1 := by omega
  have old : Descends S (view (k-1)) label := fun x hx y hy e => visible x hx y hy (lower small e)
  obtain ⟨i,conflict⟩ := persists S _ old ((clash_iff _ _).mpr (first.2 (k-1) (by omega)))
  refine ⟨i,⟨d,fun q hq => h q hq.1⟩,?_⟩
  intro j hj win
  exact (clash_iff _ _).mp conflict (higher (by omega : j ≤ k-1) win)

/-- Without a finite sufficient level the same phenomenon holds with
one cell across all future levels, provided the current label is finite. -/
theorem infinite {S : Set Query} (hard : ∀ k, ¬ Solves S (view k))
    {I : Type} [Fintype I] (label : Query → I) (m : ℕ) (visible : Descends S (view m) label) :
    ∃ i, ∀ j, ¬ Solves {q | q ∈ S ∧ label q = i} (view j) := by
  by_contra no
  have partials (i : I) : ∃ j, Solves {q | q ∈ S ∧ label q = i} (view j) :=
    Classical.byContradiction fun absent => no ⟨i,fun j s => absent ⟨j,s⟩⟩
  choose level works using partials
  let K := max m (Finset.univ.sup level)
  have know : Descends S (view K) label :=
    fun x hx y hy eq => visible x hx y hy (lower (le_max_left _ _) eq)
  apply hard K
  apply (cell_iff _ _ _ know).mpr
  intro i
  exact higher ((Finset.le_sup (f:=level) (Finset.mem_univ i)).trans (le_max_right _ _)) (works i)

/-- The correct local target for a turn is a single level just below
the OLD threshold, not a promise about all formulas. -/
theorem upgrade {S T : Set Query} {k : ℕ} {E : Query → Query}
    (before : First S (k+1)) (into : Set.MapsTo E S T)
    (step : Law S (view k) (view (k+1)) E) :
    ∀ j ≤ k+1, ¬ Solves T (view j) := by
  intro j le solves
  exact before.2 k (Nat.lt_succ_self k) (step.pullback into (higher le solves))

/-- A local detector for failure of one proposed encoding. Either a real
forced direction is lost, or a pair of old equal names is distinguished. -/
theorem expose {S : Set Query} {k : ℕ} {E : Query → Query}
    (seed : Clash S (view k)) (safe : Payload S E) (solved : Solves (E '' S) (view (k+1))) :
    ∃ x ∈ S, ∃ y ∈ S, Forced x false ∧ Forced y true ∧ view k x = view k y ∧
      view (k+1) (E x) ≠ view (k+1) (E y) := by
  obtain ⟨x,hx,y,hy,l,r,e⟩ := seed
  refine ⟨x,hx,y,hy,l,r,e,fun same => ?_⟩
  apply (clash_iff _ _).mp _ solved
  exact ⟨E x,⟨x,hx,rfl⟩,E y,⟨y,hy,rfl⟩,safe _ hx _ l,safe _ hy _ r,same⟩
end Difficulty
