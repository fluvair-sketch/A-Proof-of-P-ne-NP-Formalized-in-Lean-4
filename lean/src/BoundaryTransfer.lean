import ThroughSheet

/-! # Two genuine decision boundaries over each given search-hard germ

At each finite stage there is just ONE formula, ONE initial query, ONE
reference sheet and TWO possibly different downstream prefixes. Even the
full root-aware observation of each downstream prefix can be retained.
No same-length or unique-solution condition is assumed on those prefixes.
-/
namespace BoundaryTransfer
open Filter Topology LivePairs LiveFork OnePoint CheckedMenu NoRepair WholeFiber
open AnchoredFork ThroughSheet
open scoped Classical
noncomputable section

/-- The two limits are in the original prefix language, not the domain
of the joint reports. The two different trial bits may land at different
points. -/
structure Packet (D : Set Query) (z y : Point) where
  data : ℕ → Trace
  validAt : ∀ i, lawful D (data i)
  common : ∀ i, view i (charged (data i) false)=view i (charged (data i) true)
  source : Tendsto (fun i => profile (data i).q) atTop (𝓝 z)
  sheet : Tendsto (fun i => profile (input (data i))) atTop (𝓝 y)
  forever : ∀ s : Finset Program, ∀ᶠ i in atTop, ∀ w, Follow.Ext (data i).q w →
    ∀ x, EightWitness.mark s (data i).q w x
  U : Ultrafilter ℕ
  tail : (U : Filter ℕ) ≤ atTop
  rootAware : Point
  full : ∀ b, Tendsto (fun i => profile (charged (data i) b)) U (𝓝 rootAware)
  point : Bool → Point
  original : ∀ b t, Tendsto (fun i => profile (trial (data i) b t)) U (𝓝 (point t))

variable {D : Set Query} {z y : Point}

theorem couple (h : hard D z) (r : y ∈ fiber D z) : Nonempty (Packet D z y) := by
  obtain ⟨a,law,c,src,rec,all⟩ := ThroughSheet.sequence h r
  obtain ⟨U,tail⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨common,full⟩ := stabilize U (fun i => charged (a i) false)
  choose endpoint endAt using fun t => stabilize U (fun i => trial (a i) false t)
  refine ⟨⟨a,law,c,src,rec,all,U,tail,common,?_,endpoint,?_⟩⟩
  · rintro (_|_)
    · exact full
    · apply tendsto_pi_nhds.mpr;intro k
      refine (full.apply_nhds k).congr' ?_
      exact ((eventually_ge_atTop k).filter_mono tail).mono fun i hi =>
        (entry_eq k _ _).mpr (lower hi (c i))
  · rintro (_|_) t
    · exact endAt t
    · apply tendsto_pi_nhds.mpr;intro k
      obtain ⟨m,test⟩ := down t k
      refine ((endAt t).apply_nhds k).congr' ?_
      exact ((eventually_ge_atTop m).filter_mono tail).mono fun i hi =>
        (entry_eq k _ _).mpr (test _ _ _ _ (lower hi (c i)))

theorem signed (u : Packet D z y) (i : ℕ) (b t : Bool) : yes (trial (u.data i) b t) ↔ t=b := by
  cases b
  · exact (u.validAt i).2.2.1.2.2 t
  · exact (u.validAt i).2.2.2.2.2 t

theorem boundary (u : Packet D z y) (t : Bool) : Exceptional (u.point t) := by
  constructor
  · refine mem_closure_of_tendsto (u.original t t) ?_
    exact Eventually.of_forall fun i => ⟨_,(signed u i t t).mpr rfl,rfl⟩
  · refine mem_closure_of_tendsto (u.original (!t) t) ?_
    exact Eventually.of_forall fun i => ⟨trial (u.data i) (!t) t,
      fun h => (by decide : ∀ b : Bool, b ≠ !b) _ ((signed u i (!t) t).mp h),rfl⟩

/-- The same sequence also proves hardness in the reverse direction. -/
theorem necessity (u : Packet D z y) : hard D z ∧ y ∈ fiber D z := by
  apply WholeFiber.back
  intro s
  refine mem_closure_of_tendsto (u.source.prodMk_nhds u.sheet) ?_
  exact (u.forever s).mono fun i hi => ⟨((u.data i).q,(u.data i).w),
    ⟨(u.validAt i).1,hi _ (u.validAt i).2.1⟩,rfl⟩

theorem at_sheet (D : Set Query) (z y : Point) :
    Nonempty (Packet D z y) ↔ hard D z ∧ y ∈ fiber D z :=
  ⟨fun ⟨u⟩ => necessity u,fun h => couple h.1 h.2⟩

theorem decision {D : Set Query} {z : Point} (h : hard D z) : ∃ t, Exceptional t := by
  obtain ⟨y,hy⟩ := (projects D z).mpr h.1
  obtain ⟨u⟩ := couple h hy
  exact ⟨_,boundary u false⟩
end
end BoundaryTransfer
