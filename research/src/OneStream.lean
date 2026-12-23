import BoundaryTransfer
import TwoCores

/-! # One emission process, the whole universal obstruction set

Only finite levels are used. Each task chooses a representative in a
*joint* window if possible. Totality of a search for that representative
is NOT assumed. The tail limit here is the set of accumulation points,
not a claim of convergence in the order of successful emissions.
-/
namespace OneStream
open CheckedMenu NoRepair WholeFiber OnePoint LivePairs Filter Topology
open scoped Classical
noncomputable section

abbrev Menus := ℕ → Finset Program
abbrev Events := ℕ → Set Row

def cofinal (M : Menus) := ∀ s : Finset Program, ∃ n, ∀ m ≥ n, ∀ q, miss (M m) q → miss s q

def tailSet (E : Events) (n : ℕ) := {r | ∃ m ≥ n, r ∈ E m}

def accum (E : Events) (z y : Point) :=
  ∀ n, (z,y) ∈ closure (chart '' tailSet E n)

def window (r : Row) (k i j : ℕ) := (chart r).1 k=i ∧ (chart r).2 k=j

structure Fair (D : Set Query) (M : Menus) (E : Events) : Prop where
  paid : cofinal M
  correct : ∀ n, E n ⊆ marks D (M n)
  fills : ∀ n k i j, k ≤ n → i ≤ n → j ≤ n →
    (∃ r ∈ marks D (M n), window r k i j) → ∃ r ∈ E n, window r k i j

variable {D : Set Query} {M : Menus} {E : Events} {z y : Point}

theorem upper (h : Fair D M E) (c : accum E z y) : permanent D z y := by
  intro s
  obtain ⟨n,dominates⟩ := h.paid s
  have sub : tailSet E n ⊆ marks D s := by
    rintro r ⟨m,le,em⟩
    obtain ⟨inD,all⟩ := h.correct m em
    refine ⟨inD,fun x => ?_⟩
    obtain ⟨v,w⟩ := (EightWitness.operational _ _ _ _).mp (all x)
    exact (EightWitness.operational _ _ _ _).mpr ⟨dominates m le _ v,w⟩
  exact closure_mono (Set.image_mono sub) (c n)

theorem lower (h : Fair D M E) (p : permanent D z y) : accum E z y := by
  intro n
  obtain ⟨hz,hy⟩ := WholeFiber.back p
  have pick (k : ℕ) : ∃ r ∈ tailSet E n, window r k (z k) (y k) := by
    let m := n+k+z k+y k
    have op : IsOpen {v : Point × Point | v.2 k = y k} := by
      have ev : Continuous (fun w : Point => w k) := continuous_apply k
      have g : Continuous (fun w : Point × Point => w.2 k) := ev.comp continuous_snd
      exact (isOpen_discrete ({y k} : Set ℕ)).preimage g
    obtain ⟨_,e,t,ht,rfl⟩ := mem_closure_iff.mp (p (M m)) _ ((opened z k).inter op) ⟨rfl,rfl⟩
    obtain ⟨r,em,exactAt⟩ := h.fills m k (z k) (y k) (by unfold m;omega)
      (by unfold m;omega) (by unfold m;omega) ⟨t,ht,e⟩
    exact ⟨r,⟨m,by unfold m;omega,em⟩,exactAt⟩
  choose r inE eq using pick
  have l := ThroughSheet.converge hz.1 (fun k => (r k).1) (fun k => (eq k).1)
  have u := ThroughSheet.converge (ThroughSheet.support hy) (fun k => (FixedTests.packed (r k).1,(r k).2))
    (fun k => (eq k).2)
  exact mem_closure_of_tendsto (l.prodMk_nhds u) (Eventually.of_forall fun k => ⟨_,inE k,rfl⟩)

theorem all_at_once (h : Fair D M E) (z y : Point) :
    accum E z y ↔ hard D z ∧ y ∈ fiber D z :=
  (show accum E z y ↔ permanent D z y from ⟨upper h,lower h⟩).trans (exact_fiber _ _ _)

/-- This result needs neither a chosen convergent subsequence nor a
preselected limit. Boundedly many packets per level suffice. -/
theorem unbounded (h : Fair D M E) :
    (∀ n, (tailSet E n).Nonempty) ↔ ∀ f, ∃ q ∈ D, yes q ∧ ¬good f q := by
  constructor
  · intro tails f
    obtain ⟨n,fixed⟩ := h.paid {f}
    obtain ⟨r,m,le,he⟩ := tails n
    obtain ⟨inD,all⟩ := h.correct m he
    obtain ⟨v,w⟩ := (EightWitness.operational _ _ _ _).mp (all SelfClock.zero)
    exact ⟨_,inD,⟨_,w⟩,fixed m le _ v _ (Finset.mem_singleton_self _)⟩
  · intro each n
    obtain ⟨z,obstructed⟩ := (NoRepair.exchange D).mp each
    obtain ⟨y,hy⟩ := (projects D z).mpr obstructed.1
    have inTail := (all_at_once h z y).mpr ⟨obstructed,hy⟩ n
    obtain ⟨_,_,r,e,_⟩ := mem_closure_iff.mp inTail _ isOpen_univ (Set.mem_univ _)
    exact ⟨r,e⟩
end
end OneStream
