import NoRepair
import EightWitness

/-! # A common full legal-record fiber for every program and every start

For this theorem the two-coordinate chart includes *all joint tests* of
the actual packed input and its witness. It is not a product of two
marginals testing those words separately. We take the closure of the
images of simultaneous events, not the intersections of unrelated limits.
-/
namespace WholeFiber
open LivePairs OnePoint FixedTests CheckedMenu EightWitness NoRepair Filter Topology
open scoped Classical
noncomputable section
abbrev Row := Query × Word

def chart (r : Row) : Point × Point := (profile r.1,profile (packed r.1,r.2))
def valid (D : Set Query) := {r : Row | r.1 ∈ D ∧ Follow.Ext r.1 r.2}
def fiber (D : Set Query) (z : Point) := {y : Point | (z,y) ∈ closure (chart '' valid D)}

def marks (D : Set Query) (s : Finset Program) :=
  {r : Row | r.1 ∈ D ∧ ∀ x, mark s r.1 r.2 x}

def permanent (D : Set Query) (z y : Point) :=
  ∀ s : Finset Program, (z,y) ∈ closure (chart '' marks D s)

theorem opened (z : Point) (k : ℕ) : IsOpen {w : Point × Point | w.1 k=z k} := by
  have ev : Continuous (fun w : Point => w k) := continuous_apply k
  have g : Continuous (fun w : Point × Point => w.1 k) := ev.comp continuous_fst
  exact (isOpen_discrete ({z k} : Set ℕ)).preimage g

theorem projects (D : Set Query) (z : Point) : (fiber D z).Nonempty ↔ z ∈ side (active D) := by
  constructor
  · rintro ⟨y,hy⟩
    apply Orbit.close_side
    intro k
    have op : IsOpen {w : Point × Point | ∀ i ≤ k, w.1 i=z i} := by
      have eq : {w : Point × Point | ∀ i ≤ k, w.1 i=z i} =
          ⋂ i ∈ Finset.range (k+1), {w : Point × Point | w.1 i=z i} := by
        ext; simp
      rw [eq];apply isOpen_biInter_finset
      intro i _;exact opened z i
    obtain ⟨_,e,r,hr,rfl⟩ := mem_closure_iff.mp hy _ op (fun _ _ => rfl)
    exact ⟨r.1,⟨hr.1,⟨r.2,hr.2⟩⟩,e⟩
  · intro positive
    choose q h near using fun k => realize positive k
    choose w ok using fun k => (h k).2
    obtain ⟨U,le⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    obtain ⟨y,cy⟩ := stabilize U (fun k => (packed (q k),w k))
    have cz : Tendsto (fun k => profile (q k)) U (𝓝 z) := by
      apply tendsto_pi_nhds.mpr;intro i;apply tendsto_nhds_of_eventually_eq
      exact ((eventually_ge_atTop i).filter_mono le).mono fun k hk => near k i hk
    refine ⟨y,mem_closure_of_tendsto (cz.prodMk_nhds cy) ?_⟩
    exact Eventually.of_forall fun k => ⟨(q k,w k),⟨(h k).1,ok k⟩,rfl⟩

/-- The same germ works on every legal sheet, not just the lift chosen
by compactness. One neighborhood suffices for the entire finite menu. -/
theorem uniform {D : Set Query} {z : Point} (h : hard D z) (s : Finset Program) :
    ∃ k, ∀ q, profile q k=z k → ∀ w, Follow.Ext q w → ∀ x, mark s q w x := by
  obtain ⟨k,skip⟩ := away h s
  exact ⟨k,fun q e w p x => (operational _ _ _ _).mpr ⟨skip q e,p⟩⟩

theorem all_lifts {D : Set Query} {z y : Point} (h : hard D z) (hy : y ∈ fiber D z) :
    permanent D z y := by
  intro s
  obtain ⟨k,forced⟩ := uniform h s
  have op : IsOpen {w : Point × Point | w.1 k=z k} :=
    opened z k
  apply mem_closure_iff.mpr
  intro U openU inU
  obtain ⟨_,⟨here,eq⟩,r,goodR,rfl⟩ := mem_closure_iff.mp hy _ (openU.inter op) ⟨inU,rfl⟩
  exact ⟨_,here,r,⟨goodR.1,forced _ eq _ goodR.2⟩,rfl⟩

theorem back {D : Set Query} {z y : Point} (h : permanent D z y) :
    hard D z ∧ y ∈ fiber D z := by
  have sub : marks D ∅ ⊆ valid D := fun r e =>
    ⟨e.1,((operational _ _ _ _).mp (e.2 SelfClock.zero)).2⟩
  have sheet : y ∈ fiber D z := closure_mono (Set.image_mono sub) (h ∅)
  refine ⟨⟨(projects D z).mp ⟨y,sheet⟩,fun a old => ?_⟩,sheet⟩
  obtain ⟨k,fixed⟩ := level a
  obtain ⟨q,ok,matchQ⟩ := LimitPoint.recover entry _ old k
  have op : IsOpen {w : Point × Point | w.1 k=z k} :=
    opened z k
  obtain ⟨_,eq,r,e,rfl⟩ := mem_closure_iff.mp (h {a}) _ op rfl
  have m := ((operational _ _ _ _).mp (e.2 SelfClock.zero)).1
  exact m a (Finset.mem_singleton_self _) ((fixed _ _ (matchQ.trans (Eq.symm eq))).mp ok)

theorem exact_fiber (D : Set Query) (z y : Point) :
    permanent D z y ↔ hard D z ∧ y ∈ fiber D z := ⟨back,fun h => all_lifts h.1 h.2⟩

theorem swap (D : Set Query) : (∀ f, ∃ q ∈ D, yes q ∧ ¬good f q) ↔
    ∃ z, (fiber D z).Nonempty ∧ ∀ y ∈ fiber D z, permanent D z y := by
  rw [NoRepair.exchange];apply exists_congr;intro z
  constructor
  · intro h;exact ⟨(projects D z).mpr h.1,fun _ y => all_lifts h y⟩
  · rintro ⟨⟨y,hy⟩,all⟩;exact (back (all _ hy)).1
end
end WholeFiber
