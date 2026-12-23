import TandemLength
import TandemPrint
import TandemSymmetry

/-! Both branches are FP right inverses on every actual middle
board. Their length, binary supports and solution sets up to a
coordinate permutation agree. Common acceptance is different. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {u v : TotalAssignment} {s : Values}

def pairView (φ : CNF) (i j : ℕ) (a b : Bool) :=
  ∃ u, CNF.evalTotal u φ=true ∧ u i=a ∧ u j=b
theorem projection (z : Bits) (d : Bool) (i j : ℕ) (a b : Bool) :
    pairView (board z d) i j a b ↔ pairView (Overall.base z) i j a b := by
  simp only [pairView,truth,Overall.rows]
  exact two _ _ _ _ _ _

theorem back (z : Bits) (d : Bool) :
    Overall.compress (emit d z) = Overall.compress (Overall.hull z) := by
  apply Overall.factors
  intro i b
  rw [emit,Overall.hull,Overall.semantic (typed z d),Overall.semantic (Overall.typed z)]
  have q := projection z d i i b b
  simpa only [pairView,and_self] using q

theorem returns (d : Bool) (x : Bits) :
    Overall.compress (emit d (Overall.compress x)) = Overall.compress x :=
  (back _ d).trans (Overall.hull_same x)
theorem solved (z : Bits) (d : Bool) :
    emit d z∈ThreeSAT.language ↔ Overall.clean z := by
  rw [←Overall.verdict,back,Overall.verdict,Overall.hull_truth]

theorem agrees (z : Bits) (d : Bool) (u : TotalAssignment) :
    CNF.evalTotal u (board z d)=true ↔ CNF.evalTotal (u ∘ turn z) (board z (!d))=true := by
  rw [truth,truth]
  refine ⟨transfer,fun h => ?_⟩
  have x := transfer h
  have y : (u ∘ turn z) ∘ turn z=u := funext fun i => congrArg u (involution z i)
  rwa [y,Bool.not_not] at x

theorem intersection (z : Bits) :
    (board z true ++ board z false).Satisfiable ↔ Overall.clean z ∧ test z := by
  rw [CNF.satisfiable_iff_functionSatisfiable_internal,←both]
  exact exists_congr fun a => (cat _ _ a).trans (and_congr (truth _ _ _) (truth _ _ _))

def middle (x : Bits) := Overall.compress (Overall.source x)
theorem hard (x : Bits) :
    (board (middle x) true ++ board (middle x) false).Satisfiable ↔ x∈SAT.language := by
  rw [intersection,middle,original,Overall.viable,and_iff_right (Overall.yes x)]

theorem shared (x : Bits) :
    Elevator.Middle.asks (middle x) ∧
      (∀ d, emit d (middle x)∈ThreeSAT.language ∧ Overall.compress (emit d (middle x))=middle x) ∧
      (emit true (middle x)).length=(emit false (middle x)).length ∧
      (∀ i j a b, pairView (board (middle x) true) i j a b ↔
        pairView (board (middle x) false) i j a b) ∧
      (∀ u, CNF.evalTotal u (board (middle x) true)=true ↔
        CNF.evalTotal (u ∘ turn (middle x)) (board (middle x) false)=true) ∧
      ((board (middle x) true ++ board (middle x) false).Satisfiable ↔ x∈SAT.language) := by
  have ok := Overall.yes x
  exact ⟨(Overall.verdict _).mpr ok,fun d => ⟨(solved _ _).mpr ((Overall.viable _).mpr ok),
    returns _ _⟩,balanced _,fun i j a b => (projection _ true _ _ _ _).trans
      (projection _ false _ _ _ _).symm,fun _ => agrees _ true _,hard _⟩

end
end KnotRoundTrip.Next.Shore.Tandem
