module

public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Tactic.Choose

/-!
# Common boundaries for arbitrary Boolean observations

A test is its truth set. An ultrafilter on the full powerset of the input type
assigns a truth value to every test. Restriction to `C` forgets all other values.
A common boundary point is represented by two ultrafilters with the same
restriction, one containing `L` and the other containing its complement.

`hasCommonBoundary_iff_finiteCollisions` proves the compactness step using one
ultrafilter on the directed set of finite observations. The separate theorem
`booleanCombination_iff_finiteSupport` synthesizes an actual finite Boolean
combination from constancy on the cells of a finite observation. Neither step
requires countability, point separation, or closure of the tests.

For a Boolean-closed class the criterion simplifies to nonmembership. It does
not establish nonmembership for any particular complexity-theoretic language.
-/

@[expose] public section

namespace PNP.Observation

open Filter

variable {α : Type*} {C : Set (Set α)} {L : Set α}

/-- Finite formulas over tests in `C`, interpreted as truth sets. -/
inductive BooleanCombination (C : Set (Set α)) : Set α → Prop where
  | empty : BooleanCombination C ∅
  | test {A : Set α} : A ∈ C → BooleanCombination C A
  | compl {A : Set α} : BooleanCombination C A → BooleanCombination C Aᶜ
  | inter {A B : Set α} : BooleanCombination C A → BooleanCombination C B →
      BooleanCombination C (A ∩ B)

/-- Two inputs have identical test answers on a finite set of coordinates. -/
def AgreeOn (s : Finset C) (x y : α) : Prop :=
  ∀ T : C, T ∈ s → (x ∈ T.val ↔ y ∈ T.val)

/-- The two lifts of a common observation disagree on the language. -/
def HasCommonBoundary (C : Set (Set α)) (L : Set α) : Prop :=
  ∃ u v : Ultrafilter α, L ∈ u ∧ Lᶜ ∈ v ∧ ∀ T ∈ C, T ∈ u ↔ T ∈ v

/-- Every finite observation of `u` is realized inside each set belonging to `u`. -/
theorem realizes_finset (u : Ultrafilter α) (hL : L ∈ u) (s : Finset C) :
    ∃ x ∈ L, ∀ T : C, T ∈ s → (x ∈ T.val ↔ T.val ∈ u) := by
  have h : ∀ᶠ x in u, ∀ T : C, T ∈ s → (x ∈ T.val ↔ T.val ∈ u) := by
    apply (eventually_all_finset s).mpr
    intro T _
    by_cases ht : T.val ∈ u
    · have ht' : ∀ᶠ x in u, x ∈ T.val := ht
      exact ht'.mono fun _ hx => iff_of_true hx ht
    · have ht' : ∀ᶠ x in u, x ∉ T.val := Ultrafilter.compl_mem_iff_notMem.mpr ht
      exact ht'.mono fun _ hx => iff_of_false hx ht
  have hl : ∀ᶠ x in u, x ∈ L := hL
  exact (hl.and h).exists

/-- Each finite set of tests must have a *single pair* of opposite labels
agreeing on all its tests. The pair may vary with the finite set. -/
theorem hasCommonBoundary_iff_finiteCollisions (C : Set (Set α)) (L : Set α) :
    HasCommonBoundary C L ↔
      ∀ s : Finset C, ∃ x y : α, x ∈ L ∧ y ∉ L ∧ AgreeOn s x y := by
  classical
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩ s
    obtain ⟨x, hx, hxu⟩ := realizes_finset u hu s
    obtain ⟨y, hy, hyv⟩ := realizes_finset v hv s
    refine ⟨x, y, hx, hy, ?_⟩
    intro T ht
    exact (hxu T ht).trans ((huv T.val T.property).trans (hyv T ht).symm)
  · intro h
    choose x y hx hy hxy using h
    -- Use the same ultrafilter for both projections of the chosen pairs.
    obtain ⟨w, hw⟩ := Ultrafilter.exists_le (atTop : Filter (Finset C))
    refine ⟨w.map x, w.map y, ?_, ?_, ?_⟩
    · change ∀ᶠ s in w, x s ∈ L
      exact Eventually.of_forall hx
    · change ∀ᶠ s in w, y s ∉ L
      exact Eventually.of_forall hy
    · intro T ht
      change (∀ᶠ s in w, x s ∈ T) ↔ (∀ᶠ s in w, y s ∈ T)
      apply eventually_congr
      have he : ∀ᶠ s in (w : Filter (Finset C)), (⟨T, ht⟩ : C) ∈ s :=
        (eventually_finset_mem_atTop (⟨T, ht⟩ : C)).filter_mono hw
      exact he.mono fun s hs => hxy s ⟨T, ht⟩ hs

/-- Disjunction derived from conjunction and negation. -/
theorem BooleanCombination.union {A B : Set α}
    (ha : BooleanCombination C A) (hb : BooleanCombination C B) :
    BooleanCombination C (A ∪ B) := by
  rw [Set.union_eq_compl_compl_inter_compl]
  exact .compl (.inter (.compl ha) (.compl hb))

/-- Split a definable region `D` by successive tests. At a leaf, `L` is
constant on the remaining region, including when the region is empty. -/
private theorem synthesize (s : Finset C) (D : Set α) (hd : BooleanCombination C D)
    (h : ∀ x ∈ D, ∀ y ∈ D, AgreeOn s x y → (x ∈ L ↔ y ∈ L)) :
    BooleanCombination C (D ∩ L) := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty =>
    rcases Set.eq_empty_or_nonempty (D ∩ L) with he | ⟨x, hx, hxl⟩
    · rw [he]
      exact .empty
    · have hsub : D ⊆ L := by
        intro y hy
        have he : AgreeOn (∅ : Finset C) x y :=
          fun T ht => (Finset.notMem_empty T ht).elim
        exact (h x hx y hy he).mp hxl
      rw [Set.inter_eq_left.mpr hsub]
      exact hd
  | insert T s _ ih =>
    have branch (A : Set α) (ha : BooleanCombination C A)
        (hc : ∀ x ∈ A, ∀ y ∈ A, x ∈ T.val ↔ y ∈ T.val) :
        BooleanCombination C ((D ∩ A) ∩ L) := by
      apply ih (D ∩ A) (.inter hd ha)
      intro x hx y hy hs
      apply h x hx.1 y hy.1
      intro B hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hc x hx.2 y hy.2
      · exact hs B hb'
    have pos := branch T.val (.test T.property) fun _ hx _ hy => iff_of_true hx hy
    have neg := branch T.valᶜ (.compl (.test T.property)) fun _ hx _ hy => iff_of_false hx hy
    have both := pos.union neg
    rw [← Set.union_inter_distrib_right, Set.inter_union_compl] at both
    exact both

/-- Finite Boolean formulas are exactly the languages determined by a fixed
finite family of tests, with no restriction on the truth table. -/
theorem booleanCombination_iff_finiteSupport (C : Set (Set α)) (L : Set α) :
    BooleanCombination C L ↔
      ∃ s : Finset C, ∀ x y, AgreeOn s x y → (x ∈ L ↔ y ∈ L) := by
  classical
  constructor
  · intro h
    induction h with
    | empty => exact ⟨∅, fun _ _ _ => Iff.rfl⟩
    | @test A ha =>
      refine ⟨{⟨A, ha⟩}, ?_⟩
      exact fun _ _ hxy => hxy ⟨A, ha⟩ (Finset.mem_singleton_self _)
    | compl _ ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨s, fun x y hxy => not_congr (hs x y hxy)⟩
    | inter _ _ iha ihb =>
      obtain ⟨s, hs⟩ := iha
      obtain ⟨t, ht⟩ := ihb
      refine ⟨s ∪ t, ?_⟩
      intro x y hxy
      exact and_congr (hs x y fun B hb => hxy B (Finset.mem_union.mpr (.inl hb)))
        (ht x y fun B hb => hxy B (Finset.mem_union.mpr (.inr hb)))
  · rintro ⟨s, hs⟩
    have hu : BooleanCombination C Set.univ := by
      rw [← Set.compl_empty]
      exact .compl .empty
    rw [← Set.univ_inter L]
    exact synthesize s Set.univ hu fun x _ y _ => hs x y

/-- The common-boundary criterion for an arbitrary family of tests. -/
theorem hasCommonBoundary_iff_not_booleanCombination (C : Set (Set α)) (L : Set α) :
    HasCommonBoundary C L ↔ ¬ BooleanCombination C L := by
  rw [hasCommonBoundary_iff_finiteCollisions, booleanCombination_iff_finiteSupport]
  constructor
  · rintro h ⟨s, hs⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := h s
    exact hy ((hs x y hxy).mp hx)
  · intro hn s
    by_contra h
    have step : ∀ x y, AgreeOn s x y → x ∈ L → y ∈ L := by
      intro x y hxy hx
      by_contra hy
      exact h ⟨x, y, hx, hy, hxy⟩
    apply hn
    refine ⟨s, ?_⟩
    intro x y hxy
    exact ⟨step x y hxy, step y x fun T ht => (hxy T ht).symm⟩

/-- These three closure laws suffice to identify the generated algebra with `C`. -/
structure BooleanClosed (C : Set (Set α)) : Prop where
  empty_mem : ∅ ∈ C
  compl_mem : ∀ {A : Set α}, A ∈ C → Aᶜ ∈ C
  inter_mem : ∀ {A B : Set α}, A ∈ C → B ∈ C → A ∩ B ∈ C

/-- Specialization for a class closed under finite Boolean operations. -/
theorem hasCommonBoundary_iff_notMem (hC : BooleanClosed C) (L : Set α) :
    HasCommonBoundary C L ↔ L ∉ C := by
  rw [hasCommonBoundary_iff_not_booleanCombination]
  apply not_congr
  constructor
  · intro h
    induction h with
    | empty => exact hC.empty_mem
    | test ha => exact ha
    | compl _ ih => exact hC.compl_mem ih
    | inter _ _ iha ihb => exact hC.inter_mem iha ihb
  · exact BooleanCombination.test

end PNP.Observation
