import OwnCubeObservationColor
import FWTwist

/-! An actual transport test for a signed ring. Every forced
different-color edge is certified by a pair of original tests
which cannot be passed together after the same fixed observations.
Every link of length two preserves a color. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

namespace Turn
variable {p x y z : W} {B : Finset W} {h : W → Fin (1+1)}
    {w : ℕ} {a d : W → W}

def Edge (p : W) (B : Finset W) (x y : W) :=
  ∃ T, Core p T ∧ T \ B={x,y}

inductive Same (p : W) (B : Finset W) : W → W → Prop
  | same (x : W) : Same p B x x
  | through {x y z : W} (left : Edge p B x z) (right : Edge p B y z) : Same p B x y
  | join {x y z : W} (part : Same p B x y) (rest : Same p B y z) : Same p B x z

theorem Edge.off (e : Edge p B x y) : x∉B ∧ y∉B := by
  obtain ⟨T,_,eq⟩ := e
  exact ⟨(Finset.mem_sdiff.mp (show x∈T\B by rw [eq];simp)).2,
    (Finset.mem_sdiff.mp (show y∈T\B by rw [eq];simp)).2⟩

theorem pair_iff (typed : B⊆Checks p) (ok : All p B 1)
    (wx : x∈Checks p) (wy : y∈Checks p) :
    Edge p B x y ↔ ¬fits p (insert x (insert y B)) := by
  constructor
  · rintro ⟨T,core,eq⟩ ⟨c,paid⟩
    apply core.whole
    refine ⟨c,covers.mp (restriction ?_ (covers.mpr paid))⟩
    intro r m
    by_cases old : r∈B
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem old)
    have pair : r∈T\B := Finset.mem_sdiff.mpr ⟨m,old⟩
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at pair
    simp only [Finset.mem_insert]
    exact pair.imp_right Or.inl
  intro failed
  have all := Finset.insert_subset wx (Finset.insert_subset wy typed)
  obtain ⟨T,part,core⟩ := inside_core (fun _ m => checks.mp (all m)) failed
  have sub : T\B⊆{x,y} := by
    intro r m
    obtain ⟨g,no⟩ := Finset.mem_sdiff.mp m
    have j := part g
    simpa only [Finset.mem_insert,Finset.mem_singleton,no,or_false] using j
  have high := (all_iff typed).mp ok _ core
  have low : ({x,y} : Finset W).card≤2 :=
    (Finset.card_insert_le x {y}).trans_eq (by simp)
  exact ⟨T,core,Finset.eq_of_subset_of_card_le sub (low.trans high)⟩

theorem Edge.different (e : Edge p B x y) (color : Colors p B 1 h) : h x≠h y := by
  obtain ⟨T,core,eq⟩ := e
  intro same
  have all (i : Fin 2) : i=h y := by
    obtain ⟨r,m,rfl⟩ := color T core i
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · exact same
    rfl
  exact (by decide : (0 : Fin 2)≠1) ((all 0).trans (all 1).symm)

theorem Same.equal (hold : Same p B x y) (color : Colors p B 1 h) : h x=h y := by
  induction hold with
  | same => rfl
  | through left right =>
    exact (by decide : ∀ a b c : Fin 2, a≠c → b≠c → a=b) _ _ _
      (left.different color) (right.different color)
  | join _ _ i j => exact i.trans j

variable (b : Feedback.Native.Ring w a d) (name : Feedback.Atom (Fin w) → W)

structure Lift (p : W) (B : Finset W) : Prop where
  across : ∀ j≤b.n, Edge p B (name ((b.steps j).1,false)) (name ((b.steps j).1,true))
  along : ∀ j<b.n, Same p B (name (b.steps j)) (name (b.steps (j+1)))

theorem no_color (lift : Lift b name p B) (color : Colors p B 1 h) : False := by
  let bit (i : Fin 2) := decide (i=1)
  let g (i : Fin w) := bit (h (name (i,false)))
  have mark (j) (lt : j≤b.n) :
      signAt b g j=bit (h (name (b.steps j))) := by
    have reverse := (lift.across j lt).different color
    unfold signAt
    generalize b.steps j=v at reverse ⊢
    rcases v with ⟨i,t⟩
    cases t
    · exact (by decide : ∀ b : Bool, (false ^^ b)=b) _
    exact (by decide : ∀ x y : Fin 2, x≠y →
      (true ^^ decide (x=1))=decide (y=1)) _ _ reverse
  obtain ⟨j,lt,bad⟩ := cannot_clear b g
  exact bad ((mark j lt.le).trans ((congrArg bit ((lift.along j lt).equal color)).trans
    (mark _ lt).symm))

theorem strict (valid : p∈Shore.dom) (ok : All p B 1) (lift : Lift b name p B) :
    Gap p B 1 := by
  refine ⟨ok,fun can => ?_⟩
  obtain ⟨f,color⟩ := (coloring valid (k:=1)).mp can
  exact no_color b name lift color

end Turn

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.Turn.pair_iff
#print axioms CoastlineQ.Own.Cube.Observation.Turn.no_color
#print axioms CoastlineQ.Own.Cube.Observation.Turn.strict
