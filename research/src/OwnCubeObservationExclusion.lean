import OwnCubeObservationTwist

/-! Any one-row strict gap has already consumed every
semantically mandatory class. In particular the actual failures
of the archived preferred rings cannot themselves be vertices
of a transported obstruction, even with arbitrary extra tests. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

open Saturation hiding W
namespace Turn
variable {p x y z c : W} {B T : Finset W} {w E k : ℕ} {a d : W → W}

theorem conditional_step (width : z∈Checks p) (paid : c∈cover p B)
    (all : ∀ r∈misses p c, Semantic.same p z r) : Step p B z c := by
  refine ⟨width,paid,fun d ok => Finset.disjoint_left.mpr fun r bad fail => ?_⟩
  exact (missed.mp fail).2 ((all _ bad d ok.1).mp (ok.2 _ (Finset.mem_insert_self ..)))

theorem covered (typed : B⊆Checks p) (gap : Gap p B 1)
    (width : z∈Checks p) (need : Semantic.mandatory p z) :
    ∃ r∈B, Semantic.same p z r := by
  by_contra! out
  obtain ⟨c,fee,all⟩ := (Semantic.exact p z).mp need
  have yes : c∈cover p B := ⟨fee,fun r h =>
    Classical.byContradiction fun bad => out r h (all _ (checks.mp (typed h)) bad)⟩
  have step := conditional_step width yes
    (fun r m => all r (missed.mp m).1 (missed.mp m).2)
  exact no_zero ((step.gap 0).mp gap)

theorem consumed (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (typed : B⊆Checks p) (gap : Gap p B 1) : forcedSet p⊆B := by
  intro r req
  by_contra missing
  obtain ⟨c,f⟩ := (mandatory_iff valid no).mp (member.mp req)
  exact no_zero (((of_fault typed missing f).gap 0).mp gap)

theorem not_mandatory (typed : B⊆Checks p) (gap : Gap p B 1)
    (edge : Edge p B x y) : ¬Semantic.mandatory p x := by
  intro must
  obtain ⟨K,core,eq⟩ := edge
  have first : x∈K\B := by rw [eq];simp
  have second : y∈K\B := by rw [eq];simp
  have wx := checks.mpr (core.typed _ (Finset.mem_sdiff.mp first).1)
  have wy := checks.mpr (core.typed _ (Finset.mem_sdiff.mp second).1)
  obtain ⟨r,m,same⟩ := covered typed gap wx must
  obtain ⟨c,h⟩ := gap.1 {y} (Finset.singleton_subset_iff.mpr wy) (Finset.card_singleton _).le
  have ok := covers.mpr h
  have test := (same c ok.1).mpr (ok.2 _ (Finset.mem_union_left _ m))
  apply (pair_iff typed gap.1 wx wy).mp ⟨K,core,eq⟩
  refine ⟨c,covers.mp ⟨ok.1,fun z a => ?_⟩⟩
  rcases Finset.mem_insert.mp a with rfl|a
  · exact test
  exact ok.2 _ (by simpa using a)

theorem two_classes (gap : Gap p B 1)
    (core : Core p T) (ok : c∈cover p B) :
    ∃ x∈misses p c, ∃ y∈misses p c, ¬Semantic.same p x y := by
  obtain ⟨x,_,hit⟩ := excludes core ok.1
  refine ⟨x,hit,?_⟩
  by_contra! no
  exact no_zero (((conditional_step (checks.mpr (missed.mp hit).1) ok no).gap 0).mp gap)

variable (b : Feedback.Native.Ring w a d) (name : Feedback.Atom (Fin w) → W)

theorem fresh (valid : p∈Shore.dom) (typed : B⊆Checks p) (all : All p B 1)
    (transport : Lift b name p B) (j : ℕ) (range : j≤b.n) (side : Bool) :
    ¬Semantic.mandatory p (name ((b.steps j).1,side)) := by
  have gap := strict b name valid all transport
  have edge := transport.across j range
  cases side
  · exact not_mandatory typed gap edge
  obtain ⟨K,core,eq⟩ := edge
  exact not_mandatory (y:=name ((b.steps j).1,false)) typed gap
    ⟨K,core,eq.trans (Finset.pair_comm ..)⟩

theorem old_names {A R : W → W} {S : Finset W} {L : List (Finset W)} {board : Board E}
    (rings : Rings board A R k S L) (no : board.page∉Shore.Q)
    (typed : B⊆Checks board.page) (all : All board.page B 1)
    (transport : Lift b name board.page B) (j : ℕ) (range : j≤b.n) (side : Bool)
    (Z : Finset W) (m : Z∈L) :
    name ((b.steps j).1,side)∉Z := by
  intro hit
  have sub := consumed board.valid no typed (strict b name board.valid all transport)
  have inside := sub (rings.forced ((rings.each Z m).2.1 hit))
  cases side
  · exact (transport.across j range).off.1 inside
  exact (transport.across j range).off.2 inside

end Turn

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.Turn.covered
#print axioms CoastlineQ.Own.Cube.Observation.Turn.not_mandatory
#print axioms CoastlineQ.Own.Cube.Observation.Turn.two_classes
#print axioms CoastlineQ.Own.Cube.Observation.Turn.fresh
#print axioms CoastlineQ.Own.Cube.Observation.Turn.old_names
