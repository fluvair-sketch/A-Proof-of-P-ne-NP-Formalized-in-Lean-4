import FairCover

/-! # The topological order of the quantifiers

No finite query defeats every FP program. At a nonstandard point the
statement uses coordinatewise stabilization, not an algorithm evaluated
on an infinite string. In particular the convergence of a selected
subsequence must not be presumed effective.
-/
namespace RepairQuantifier
open CheckedMenu LivePairs OnePoint WholeFiber NoRepair EightWitness
open BoundaryTransfer Filter Topology
open scoped Classical
noncomputable section

/-- One source is fixed before the entire joint fiber, before arbitrary
batches and before every initial phase. The *neighborhood* may shrink. -/
def universal (D : Set Query) (z : Point) :=
  (fiber D z).Nonempty ∧
  (∀ s : Finset Program, ∃ k, ∀ q, profile q k=z k →
    ∀ w, Follow.Ext q w → ∀ x, mark s q w x) ∧
  ∀ y ∈ fiber D z, permanent D z y ∧ Nonempty (Packet D z y)

theorem pointwise (D : Set Query) (z : Point) : universal D z ↔ hard D z := by
  constructor
  · rintro ⟨⟨y,hy⟩,_,all⟩;exact (WholeFiber.back (all _ hy).1).1
  · intro h
    exact ⟨(projects D z).mpr h.1,WholeFiber.uniform h,
      fun _ hy => ⟨all_lifts h hy,couple h hy⟩⟩

theorem switch (D : Set Query) :
    (∀ f : Program, ∃ q ∈ D, ∃ w, ∀ x, mark {f} q w x) ↔ ∃ z, universal D z := by
  simp_rw [pointwise]
  rw [← NoRepair.exchange]
  apply forall_congr';intro f
  constructor
  · rintro ⟨q,d,w,m⟩
    obtain ⟨no,e⟩ := (operational _ _ _ _).mp (m SelfClock.zero)
    exact ⟨q,d,⟨w,e⟩,no _ (Finset.mem_singleton_self _)⟩
  · rintro ⟨q,d,⟨w,e⟩,no⟩
    refine ⟨q,d,w,fun x => (operational _ _ _ _).mpr ⟨?_,e⟩⟩
    simpa [miss] using no

theorem r1 : PNP.ArithmeticTransfer.SourceTransfer ↔ ∃ z, universal Set.univ z := by
  simp_rw [pointwise];exact NoRepair.r1

theorem full (D : Set Query) (z y : Point) :
    OneStream.accum (FairCover.events D) z y ↔ universal D z ∧ y ∈ fiber D z := by
  rw [pointwise,FairCover.exact_set]

/-- The stronger reading with one neighborhood before all programs is
inconsistent, even at a genuine hard point, since that neighborhood
contains an ordinary live query. -/
theorem no_uniform_window {D : Set Query} {z : Point} (hy : (fiber D z).Nonempty) :
    ¬ ∃ k, ∀ f : Program, ∀ q ∈ D, profile q k=z k → yes q → ¬good f q := by
  rintro ⟨k,no⟩
  obtain ⟨q,⟨inD,live⟩,e⟩ := LimitPoint.recover entry _ ((projects D z).mp hy) k
  obtain ⟨f,ok⟩ := hardwire _ live
  exact no f q inD e live ok

/-- A necessary condition on every convergent sequence of real queries.
The effective length splitter in the notes violates this for every
computable sequence escaping the finite words. -/
theorem stabilizes {z : Point} {q : ℕ → Query}
    (h : Tendsto (fun i => profile (q i)) atTop (𝓝 z))
    {A : Complexity.Language} (hp : A ∈ Complexity.P) :
    ∃ n, ∀ i ≥ n, ∀ j ≥ n, (FixedTests.packed (q i) ∈ A ↔ FixedTests.packed (q j) ∈ A) := by
  obtain ⟨k,table⟩ := (FixedTests.test_iff A).mp hp
  have stable : ∀ᶠ i in atTop, profile (q i) k=z k :=
    (h.apply_nhds k) (isOpen_discrete ({z k} : Set ℕ) |>.mem_nhds (Set.mem_singleton _))
  obtain ⟨n,eq⟩ := eventually_atTop.1 stable
  refine ⟨n,fun i hi j hj => ?_⟩
  exact decide_eq_decide.mp (table.constant_on_types
    (u:=FixedTests.packed (q i)) (v:=FixedTests.packed (q j))
    ((entry_eq k _ _).mp ((eq i hi).trans (eq j hj).symm)))
end
end RepairQuantifier
