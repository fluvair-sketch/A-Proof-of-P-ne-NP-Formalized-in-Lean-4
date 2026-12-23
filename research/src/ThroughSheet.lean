import AnchoredFork

/-! # Preserve a selected legal limit sheet through the search-to-decision passage

The two private descendant prefixes may be different. The reference
sheet is an extension of their common starting query. We do not ask it to
extend both descendants. Every displayed trace was selected as a unit.
-/
namespace ThroughSheet
open NoRepair CheckedMenu OnePoint LivePairs LiveFork FixedTests WholeFiber AnchoredFork
open CarryRoot Filter Topology
open scoped Classical
noncomputable section

structure Trace where
  q : Query
  w : Word
  left : Prefix
  right : Prefix

def lawful (D : Set Query) (a : Trace) :=
  a.q ∈ D ∧ Follow.Ext a.q a.w ∧ arm a.q a.left false ∧ arm a.q a.right true

def input (a : Trace) := (packed a.q,a.w)
def port (a : Trace) (b : Bool) := if b then a.right else a.left
def charged (a : Trace) (b : Bool) := node a.q (port a b)
def trial (a : Trace) (b t : Bool) := child (a.q.1,port a b) t

theorem finite_step {D : Set Query} {z y : Point} (hz : hard D z) (hy : y ∈ fiber D z)
    (k : ℕ) : ∃ a, lawful D a ∧ profile a.q k=z k ∧ profile (input a) k=y k ∧
      view k (charged a false) = view k (charged a true) := by
  have atMenu := all_lifts hz hy (suite k)
  have op : IsOpen {v : Point × Point | v.2 k = y k} := by
    have ev : Continuous (fun w : Point => w k) := continuous_apply k
    have g : Continuous (fun w : Point × Point => w.2 k) := ev.comp continuous_snd
    exact (isOpen_discrete ({y k} : Set ℕ)).preimage g
  obtain ⟨_,⟨f,l⟩,r,h,rfl⟩ := mem_closure_iff.mp atMenu _ ((opened z k).inter op) ⟨rfl,rfl⟩
  obtain ⟨bad,ok⟩ := (EightWitness.operational _ _ _ _).mp (h.2 SelfClock.zero)
  obtain ⟨u,v,b,c,e⟩ := create r.1 k ⟨r.2,ok⟩ bad
  exact ⟨⟨r.1,r.2,u,v⟩,⟨h.1,ok,b,c⟩,f,l,e⟩

/-- An equality at the current index i gives convergence, provided the
point being approximated is supported on actual words. -/
theorem converge {S : Set Query} {z : Point} (h : z ∈ side S) (q : ℕ → Query)
    (e : ∀ i, profile (q i) i=z i) : Tendsto (fun i => profile (q i)) atTop (𝓝 z) := by
  apply tendsto_pi_nhds.mpr;intro k
  apply tendsto_nhds_of_eventually_eq
  refine (eventually_ge_atTop k).mono fun i hi => ?_
  obtain ⟨r,_,near⟩ := realize h i
  exact (refines _ _ hi (q i) r ((e i).trans (near i le_rfl).symm)).trans (near k hi)

theorem support {D : Set Query} {z y : Point} (hy : y ∈ fiber D z) : y ∈ side Set.univ := by
  have e : Continuous (fun v : Point × Point => v.2) := continuous_snd
  have g : chart '' valid D ⊆ Prod.snd ⁻¹' side Set.univ := by
    rintro _ ⟨r,_,rfl⟩;exact subset_closure ⟨_,Set.mem_univ (packed r.1,r.2),rfl⟩
  exact closure_minimal g ((show IsClosed (side Set.univ) from isClosed_closure).preimage e) hy

/-- One sequence of actual records works against all fixed finite
menus. There is no enumeration of all programs in the sequence index. -/
theorem sequence {D : Set Query} {z y : Point} (hz : hard D z) (hy : y ∈ fiber D z) :
    ∃ a : ℕ → Trace, (∀ i, lawful D (a i)) ∧
      (∀ i, view i (charged (a i) false)=view i (charged (a i) true)) ∧
      Tendsto (fun i => profile (a i).q) atTop (𝓝 z) ∧
      Tendsto (fun i => profile (input (a i))) atTop (𝓝 y) ∧
      ∀ s : Finset Program, ∀ᶠ i in atTop, ∀ w, Follow.Ext (a i).q w →
        ∀ x, EightWitness.mark s (a i).q w x := by
  choose a eligible qkey wkey sides using finite_step hz hy
  have c := converge hz.1 (fun i => (a i).q) qkey
  refine ⟨a,eligible,sides,c,converge (support hy) (fun i => input (a i)) wkey,fun s => ?_⟩
  obtain ⟨k,now⟩ := WholeFiber.uniform hz s
  have coord : ∀ᶠ i in atTop, profile (a i).q k=z k :=
    (c.apply_nhds k) (isOpen_discrete ({z k} : Set ℕ) |>.mem_nhds (Set.mem_singleton _))
  exact coord.mono fun i e => now _ e
end
end ThroughSheet
