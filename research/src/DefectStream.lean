import TimeLimit

/-! # When the temporal defect forces the actual fair stream to continue

The hypothesis is about two lifts of the SAME complete P profile or about
a failure of the two limit orders for the actual verified repertoire.
Neither hypothesis is inferred just from having many nontrivial fibers.
-/
namespace DefectStream
open PNP LivePairs OnePoint FixedTests CheckedMenu FullExterior TimeLimit OneStream Filter
open scoped Classical
noncomputable section

theorem follows {u : Lift} (d : defect u) (s : Finset Program) :
    ∃ q, yes q ∧ miss s q := by
  have m : ∀ᶠ q in u, ∀ f ∈ s, ¬good f q := by
    apply (eventually_all_finset _).mpr
    intro f hf
    exact Ultrafilter.compl_mem_iff_notMem.mpr (show NoRepair.win f ∉ u from fun x => d.2 ⟨f,x⟩)
  exact ((show ∀ᶠ q in u, yes q from d.1).and m).exists

theorem source {u : Lift} (d : defect u) : ArithmeticTransfer.SourceTransfer := by
  apply CheckedMenu.r1.mpr
  intro f
  obtain ⟨q,h,m⟩ := follows d {f}
  exact ⟨q,h,m f (Finset.mem_singleton_self _)⟩

/-- A *global* equivalence, not the assertion that any given search
obstruction has a negative lift directly over that point. -/
theorem opposite : ArithmeticTransfer.SourceTransfer ↔ ∃ u v : Lift, opposed u v := by
  constructor
  · intro r
    obtain ⟨U,p⟩ := LivePairs.one_coupling.mp r
    refine ⟨U.map Prod.fst,U.map Prod.snd,?_,?_,?_⟩
    · funext t
      obtain ⟨k,c⟩ := (test_iff _).mp t.property
      apply decide_eq_decide.mpr
      change (∀ᶠ a in (U : Filter LivePairs.Pair), packed a.1 ∈ t.val) ↔ (∀ᶠ a in (U : Filter LivePairs.Pair), packed a.2 ∈ t.val)
      exact eventually_congr ((p.fixed k).mono fun a e => decide_eq_decide.mp
        (c.constant_on_types (u:=packed a.1) (v:=packed a.2) e))
    · change ∀ᶠ a in (U : Filter LivePairs.Pair), yes a.1
      exact p.split.mono fun _ h => h.1
    · change ¬ ∀ᶠ a in (U : Filter LivePairs.Pair), yes a.2
      intro h
      obtain ⟨_,a,b⟩ := (p.split.and h).exists
      exact a.2 b
  · rintro ⟨u,v,h⟩;exact source (of_opposed h)

theorem unconditional_iff {M : Menus} (c : cofinal M) :
    (∃ u, timeFirst M u ∧ ¬spaceFirst M u) ↔ ArithmeticTransfer.SourceTransfer := by
  constructor
  · rintro ⟨u,h⟩;exact source ((commutator c u).mp h)
  · intro r;obtain ⟨u,_,h⟩ := opposite.mp r
    exact ⟨u,(commutator c u).mpr (of_opposed h)⟩

/-- The standard, positive-only generator. It need not be given a
nonstandard point or a negative witness at run time. -/
theorem runs {M : Menus} {E : Events} (f : Fair Set.univ M E) :
    (∀ n, (tailSet E n).Nonempty) ↔ ∃ u, timeFirst M u ∧ ¬spaceFirst M u := by
  rw [OneStream.unbounded f,unconditional_iff f.paid,CheckedMenu.r1];simp

theorem from_fiber {M : Menus} {E : Events} (f : Fair Set.univ M E)
    {u v : Lift} (h : opposed u v) : ∀ n, (tailSet E n).Nonempty :=
  (runs f).mpr ⟨_,(commutator f.paid u).mpr (of_opposed h)⟩
end
end DefectStream
