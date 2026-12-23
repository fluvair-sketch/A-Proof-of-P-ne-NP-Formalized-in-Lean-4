import PublicGrid
import FixedGrid
import Commitment
import GridLoss

/-! # The context, history and observation-level interfaces -/
namespace ContextEndpoint
open PNP LivePairs LiveFork OnePoint MagicGrid ForkCover GermSquare
open scoped Classical
noncomputable section

/-- In a previously paired fiber let a,b,c,d count the 00,01,10,11
outcomes of one new test. Its optimal retained pair count is exactly the
minimum active-line loss for the two refined public cells. -/
def refinedCost (a b c d : ℕ) (X Y : Grid) :=
  ((a+b) * GridLoss.loss false X + (a+c) * GridLoss.loss true X) +
  ((c+d) * GridLoss.loss false Y + (b+d) * GridLoss.loss true Y)

theorem rematch (a b c d : ℕ) : ∃ X Y,
    refinedCost a b c d X Y = Visibility.replay a b c d ∧
    refinedCost a b c d X Y + Visibility.gap b c = a+b+c+d ∧
    ∀ U V, refinedCost a b c d X Y ≤ refinedCost a b c d U V := by
  obtain ⟨X,hx⟩ := GridLoss.attainable (a+b) (a+c)
  obtain ⟨Y,hy⟩ := GridLoss.attainable (c+d) (b+d)
  have e : refinedCost a b c d X Y = Visibility.replay a b c d := congrArg₂ Nat.add hx hy
  refine ⟨X,Y,e,?_,fun U V => ?_⟩
  · rw [e];exact Visibility.replay_add_gap _ _ _ _
  · rw [e]
    exact Nat.add_le_add (GridLoss.cell_bound _ _ U) (GridLoss.cell_bound _ _ V)

/-- At the actual old rotating clock experiment there is always a strongly
contextual cell. A fixed complete level, however, destroys all of these
particular contextual cells, independent of the clock stage. -/
theorem contrast :
    (∀ i, ∃ a, strong (common (ContextLaw.fiber (Gear.sample i) (Gear.report i) a))) ∧
    (∃ k, ∀ j ≥ k, ∀ i a, ¬ strong (common (ContextLaw.fiber (Gear.sample i) (view j) a))) := by
  constructor
  · intro i
    exact (ContextLaw.obstruction_iff _ _).mpr ((DescentLaw.clash_iff _ _).mp
      (WorkingWheel.nontrivial i).1)
  · obtain ⟨K,h⟩ := WorkingWheel.joint
    refine ⟨K,fun j le i a bad => ?_⟩
    have both := (obstruction _).mp bad
    obtain ⟨p,⟨hp,ep⟩,l⟩ := both false
    obtain ⟨q,⟨hq,eq⟩,r⟩ := both true
    exact h j le i p hp false l q hq r (ep.trans eq.symm)

def allButSix (S : Set Query) :=
    (∀ c : Context, SixReceipts.simultaneous S {d | d ≠ c}) ∧
      ¬ SixReceipts.simultaneous S Set.univ

theorem local_equivalence (S : Set Query) : allButSix S ↔ strong (common S) := by
  rw [allButSix,SixReceipts.all_iff,no_common_iff,obstruction]
  exact ⟨And.right,fun m => ⟨SixReceipts.punctured _,m⟩⟩

theorem point (z : Point) :
    (Switch z ↔ strong (germ z)) ∧
    (strong (germ z) ↔ ∀ k, allButSix (cell z k)) ∧
    (strong (germ z) ↔ ¬ ∃ X, PublicGrid.Visible X ∧ PublicGrid.responsive z X) := by
  refine ⟨(at_point _).symm,?_,(at_point _).trans (PublicGrid.barrier _)⟩
  rw [at_point,persistent]
  exact forall_congr' fun k => ((local_equivalence _).trans (obstruction _)).symm

/-- Only the equivalence is established: existence of the point is not. -/
theorem criterion : ArithmeticTransfer.SourceTransfer ↔
    ∃ z : Point, ∀ k, allButSix (cell z k) := by
  rw [GermSquare.criterion]
  exact exists_congr fun z => (point z).2.1

theorem if_available {z : Point} (h : strong (germ z)) :
    ArithmeticTransfer.SourceTransfer ∧ Complexity.P ≠ Complexity.NP ∧ ¬ Branches.LocalMove z := by
  have src := GermSquare.criterion.mpr ⟨z,h⟩
  exact ⟨src,ArithmeticTransfer.separation_of_transfer src,(point_iff _).mp h.2⟩
end
end ContextEndpoint
