import Space
import KernelRows

/-! Quantifier exchange on the original time axis and the induced
eight-slot Cauchy observable. The two iterated limits are different
orders of evaluation. No axiom interchanges those limits. -/
namespace SecondExchange
open CheckedMenu LivePairs FixedTests FullExterior TimeLimit Filter OneStream
open Weave.OddCube
open scoped Classical
noncomputable section

/-- A condition holds at every temporal defect exactly when a single
FP program covers its exceptions among the live queries. -/
theorem transfer (R : Query → Prop) :
    (∃ f : Program, ∀ q, yes q → ¬good f q → R q) ↔
      ∀ u : Lift, defect u → ∀ᶠ q in u, R q := by
  constructor
  · rintro ⟨f,works⟩ u d
    have lost : ∀ᶠ q in u, ¬good f q :=
      Ultrafilter.compl_mem_iff_notMem.mpr (show NoRepair.win f ∉ u from fun e => d.2 ⟨f,e⟩)
    exact ((show ∀ᶠ q in u, yes q from d.1).and lost).mono fun q e => works q e.1 e.2
  · intro all
    by_contra! bad
    have each (s : Finset Program) : ∃ q, yes q ∧ miss s q ∧ ¬R q := by
      obtain ⟨f,covers⟩ := dominate s
      obtain ⟨q,y,n,r⟩ := bad f
      exact ⟨q,y,covers q n,r⟩
    choose pick pos lost negative using each
    obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset Program))
    have d : defect (U.map pick) := by
      refine ⟨?_,?_⟩
      · change ∀ᶠ s in U, yes (pick s)
        exact Eventually.of_forall pos
      · rintro ⟨f,h⟩
        have ok : ∀ᶠ s in U, good f (pick s) := h
        obtain ⟨s,win,mem⟩ := (ok.and ((eventually_finset_mem_atTop f).filter_mono hU)).exists
        exact lost s f mem win
    obtain ⟨s,ok⟩ := (show ∀ᶠ s in U, R (pick s) from all _ d).exists
    exact negative s ok

theorem weave_iff {m : ℕ} (hm : 0 < m) (A : Query → Panel m) :
    Weaves A ↔ ∀ u : Lift, defect u → ∀ k, ∀ᶠ q in u, Square k q (A q) := by
  constructor
  · exact fun w u d k => (along w d k ∅).mono fun _ h => h.2.1
  · intro all k S
    apply (transfer _).mpr
    intro u d
    obtain ⟨l,cutoff⟩ := dark_level hm S
    have lost : ∀ᶠ q in u, miss S q := by
      have no := loss_all d (fun _ => S) 0
      exact (show ∀ᶠ q in u, ¬¬miss S q from Ultrafilter.compl_mem_iff_notMem.mpr no).mono
        fun _ => not_not.mp
    exact (lost.and (all u d (max k l))).mono fun q h =>
      ⟨h.1, weaken (le_max_left _ _) h.2, cutoff _ (le_max_right _ _) _ _ h.2⟩

def readRows (q : Query) (B : Panel 7) (k : ℕ) (d : List ℕ → Filling) :
    Corner → Filling := fun i => d (obs k (packed q) (B (e i)))

/-- The same arbitrary decoder sees the complete public board on every row.
It has no external row label and gets no private root witness. -/
theorem spatial (q : Query) (B : Panel 7) (k : ℕ) (sq : Square k q B) :
    total K15Code.f (truthRow q B) = 1 ∧
    ∀ d, total K15Code.f (readRows q B k d) = 0 := by
  refine ⟨total_truth q B sq.1 _ odd_k15, fun d => ?_⟩
  have fixed : readRows q B k d = fun _ => d (obs k (packed q) (B none)) :=
    funext fun i => congrArg d (sq.2.1 (e i) none)
  rw [fixed,total_const]

def returned (M : Menus) (t : ℕ) (q : Query) (B : Panel 7) : Corner → Filling :=
  fun i j => decide (cell q B (e i) (e j) ∈ hit M t)

def value (A : Query → Panel 7) (M : Menus) (q : Query) (t : ℕ) :=
  total K15Code.f (returned M t q (A q))

theorem early {A : Query → Panel 7} {M : Menus} {q : Query} {t : ℕ}
    (h : dark (M t) q (A q)) : value A M q t = 0 := by
  have no : returned M t q (A q) = fun _ _ => false := by
    funext i j
    exact decide_eq_false (fun g => g (h (e i) (e j)))
  rw [value,no,total_const]

theorem late {A : Query → Panel 7} {M : Menus} (c : cofinal M) (q : Query)
    (h : Realizes q (A q)) : ∀ᶠ t in atTop, value A M q t = 1 := by
  have full : ∀ᶠ t in atTop, ∀ i j : Corner,
      cell q (A q) (e i) (e j) ∈ hit M t ↔ yes (cell q (A q) (e i) (e j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => TimeLimit.real c _
  apply full.mono
  intro t ok
  have exactRows : returned M t q (A q) = truthRow q (A q) :=
    funext fun i => funext fun j => decide_eq_decide.mpr (ok i j)
  rw [value,exactRows,total_truth q _ h _ odd_k15]

/-- Choose one spatial assignment before the menu stream, the time cut
and the observation level. The roots in the conclusion are conditional
only on an ordinary failure of one specified FP attempt. -/
theorem finite_weave :
    ∃ A : Query → Panel 7, Weaves A ∧ ∀ M : Menus, cofinal M → ∀ k N : ℕ,
      ∃ f : Program, ∀ q, yes q → ¬good f q →
        Square k q (A q) ∧
        (∀ d, total K15Code.f (readRows q (A q) k d) = 0) ∧
        (∀ t ≤ N, miss (M t) q ∧ value A M q t = 0) ∧
        ∀ᶠ t in atTop, value A M q t = 1 := by
  obtain ⟨A,w⟩ := uniform (m:=7) (by decide)
  refine ⟨A,w,fun M c k N => ?_⟩
  obtain ⟨f,ok⟩ := w k ((Finset.range (N+1)).biUnion M)
  refine ⟨f,fun q live lost => ?_⟩
  obtain ⟨n,sq,blind⟩ := ok q live lost
  refine ⟨sq,(spatial q _ k sq).2,?_,late c q sq.1⟩
  intro t le
  have sub : M t ⊆ (Finset.range (N+1)).biUnion M :=
    fun _ mem => Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (by omega),mem⟩
  exact ⟨fun g hg => n g (sub hg),early (fun i j g hg => blind i j g (sub hg))⟩

/-- Take the two limits on the very same roots, using the very same K15
kernel. There is no need to reselect u after observing the clock. -/
theorem two_orders {A : Query → Panel 7} (w : Weaves A) {M : Menus} (c : cofinal M)
    {u : Lift} (broken : timeFirst M u ∧ ¬spaceFirst M u) :
    (∀ t, ∀ᶠ q in u, value A M q t = 0) ∧
    (∀ᶠ q in u, ∀ᶠ t in atTop, value A M q t = 1) := by
  have d := (commutator c u).mp broken
  exact ⟨fun t => (along w d 0 (M t)).mono fun _ h => early h.2.2,
    (along w d 0 ∅).mono fun q h => late c q h.2.1.1⟩

end
end SecondExchange

#print axioms SecondExchange.transfer
#print axioms SecondExchange.weave_iff
#print axioms SecondExchange.spatial
#print axioms SecondExchange.finite_weave
#print axioms SecondExchange.two_orders
