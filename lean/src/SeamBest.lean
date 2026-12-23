import SeamOrder
import SeamCompile

/-! The complete reverse expansion and the highest positive
packet over the same middle input. No presentation indicator
is required in the answering program. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

open Spot.Ordered (sample ticket crown)
open Thread (candidate best)
open Shores (span payload side)
open Flags (graph)
open Elevator.Middle (asks)

theorem top_bound {r : W} (h : proofAt G d (board w) r) (n : ℕ) :
    Shape.encode n r≤Shape.encode n ticket := by
  have t := ((certificate _ _ _ _).mp h).2.1
  have a := (Flags.original _ _ _).mp ((Flags.logic _ _ _ _).mp t).1
  cases e : Assignment.get r 2
  · exact Flags.below a.1.1 e n
  have b := a.2.1.1
  rw [Spot.Free.public_data] at b
  exact Spot.Ordered.maximum_code _ _ a.1.2 a.1.1 e (Spot.Free.forced w e b)

theorem present (G : Graph) (w : W) (d : Bool) :
    text G d (board w)∈ThreeSAT.language :=
  (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,tickets G d (i:=0) (by omega)⟩

theorem peak (G : Graph) (w : W) (d : Bool) :
    best (text G d (board w)) (crown (text G d (board w))) := by
  let x := text G d (board w)
  obtain ⟨a,t,_⟩ := Thread.max_unique x
  obtain ⟨_,v,c⟩ := Twin.canonical t (present G w d)
  have m : a≤crown x := c.trans_le (top_bound v _)
  have p : ThreeSAT.Witness x ticket := tickets G d (w:=w) (i:=0) (by omega)
  exact (le_antisymm m (t.2 _ (Shape.accepted p))) ▸ t

def print (d : Bool) (z : W) :=
  if Flags.marked z then formula (graph z) d z else Elevator.Middle.expand z
def emit (d : Bool) (z : W) := (print d z).encode
def top (z : W) :=
  if Flags.marked z then crown (emit false z) else LiftAnswers.solve z

theorem marked (d : Bool) (w : W) : print d (board w)=formula (graph (board w)) d (board w) :=
  ite_eq_left (Flags.entry w)
theorem entry (d : Bool) (w : W) :
    emit d (board w)=text (graph (board w)) d (board w) := by rw [emit,marked];rfl

theorem same (d : Bool) (z : W) : (emit d z).length=(emit false z).length := by
  rw [emit,emit,print,print];split
  · exact identical _ _ _
  rfl
theorem fast (d : Bool) : emit d∈FP := by
  refine mem_FP_of_eq (Flags.test_fp.ite_mem_FP (compiled d) Elevator.Middle.right_fast)
    fun z => ?_
  rw [emit,print];split <;> rfl
theorem top_fp : top∈FP := by
  have h := mem_FP_comp (fast false) Spot.Ordered.crown_fp
  exact Flags.test_fp.ite_mem_FP h LiftAnswers.solve_fp

theorem exact_three (d : Bool) (z : W) : (print d z).Is3CNF := by
  rw [print];split
  · exact typed _ _ _
  exact Elevator.Middle.valid _
theorem decision (d : Bool) (z : W) : emit d z∈ThreeSAT.language ↔ asks z := by
  by_cases t : Flags.marked z
  · obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,t⟩
    rw [entry];exact iff_of_true (present _ _ _) (NameSwap.panel_yes _)
  rw [emit,print,ite_eq_right t];exact Elevator.Middle.answer _

theorem best_all (d : Bool) (z : W) : best (emit d z) (top z) := by
  rw [top];split
  · rename_i m
    have q : crown (emit false z)=crown (emit d z) := by simp only [crown,span,same d]
    rw [q]
    obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,m⟩
    rw [entry];exact peak _ _ _
  rename_i m
  rw [emit,print,ite_eq_right m];exact LiftAnswers.selected _

theorem answer_eq (z a : W) (d : Bool) :
    Positive.yes (emit false z) a ↔ Positive.yes (emit d z) a := by
  rw [Positive.accepts (best_all false _),Positive.accepts (best_all d _),span,span,same d]

end
end KnotRoundTrip.Next.Seam
