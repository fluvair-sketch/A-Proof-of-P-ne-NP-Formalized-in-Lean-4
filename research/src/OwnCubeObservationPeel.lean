import OwnCubeObservationReduction

/-! Remove the globally mandatory rows and then one spelling of
the initial-head test. The transformed gap is on the same packet
with all of those tests now fixed. No class table is supplied to
the machine. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

open Saturation hiding W
open PNPBlueprint.FixedAlternation.NativeSafety
variable {p z c : W} {B T U : Finset W} {k : ℕ} {j l : ℕ} {A : TM j} {H : W → W}

theorem forced_checks (p : W) : forcedSet p⊆Checks p :=
  fun _ m => checks.mpr (member.mp m).1

theorem add_forced (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (typed : B⊆Checks p) (more : U⊆forcedSet p) (off : Disjoint U B) (k : ℕ) :
    Gap p B (U.card+k) ↔ Gap p (B∪U) k := by
  induction U using Finset.induction_on generalizing k with
  | empty => simp
  | @insert z U out ih =>
    have must := more (Finset.mem_insert_self z _)
    obtain ⟨c,fault⟩ := (mandatory_iff valid no).mp (member.mp must)
    have left := (Finset.subset_insert z U).trans more
    have rest := Disjoint.mono_left (Finset.subset_insert z U) off
    have gap : z∉B∪U := fun m => (Finset.mem_union.mp m).elim
      (Finset.disjoint_left.mp off (Finset.mem_insert_self ..)) out
    have one := of_fault (Finset.union_subset typed (left.trans (forced_checks p))) gap fault
    rw [Finset.card_insert_of_notMem out,show U.card+1+k=U.card+(k+1) by omega,
      ih left rest (k+1),one.gap,Finset.union_insert]

theorem first_part (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (base : B⊆forcedSet p) (k : ℕ) :
    Gap p B ((forcedSet p \ B).card+k) ↔ Gap p (forcedSet p) k := by
  have h : Disjoint (forcedSet p \ B) B :=
    Finset.disjoint_left.mpr fun _ m => (Finset.mem_sdiff.mp m).2
  have eq : B∪(forcedSet p \ B)=forcedSet p := by
    ext r
    simp only [Finset.mem_union,Finset.mem_sdiff]
    by_cases old : r∈B
    · exact iff_of_true (Or.inl old) (base old)
    simp [old]
  rw [add_forced valid no (base.trans (forced_checks p)) Finset.sdiff_subset h,eq]

def grounded (A : TM j) (l : ℕ) :=
  insert (Head.automatic (Shore.page A l)) (forcedSet (Shore.page A l))

attribute [local irreducible] Head.names

theorem hold_head (real : Shore.real A l) (high : 131072≤(Shore.page A l).length)
    (fallback : Default H) :
    let p := Shore.page A l
    Step p (forcedSet p) (Head.automatic p) (H p) := by
  obtain ⟨yes,only⟩ := fallback _ A l real high
  have first := Head.actual A l
  refine ⟨checks.mpr (Head.size first),yes,fun d ok => ?_⟩
  rw [only]
  apply Finset.disjoint_left.mpr
  intro z a b
  have also := Semantic.lift (Head.same first (Head.mem.mp a))
  exact (missed.mp b).2 ((also d ok.1).mp (ok.2 _ (Finset.mem_insert_self ..)))

theorem after_head (real : Shore.real A l) (high : 131072≤(Shore.page A l).length)
    (fallback : Default H) (base : B⊆forcedSet (Shore.page A l)) (k : ℕ) :
    let p := Shore.page A l
    Gap p B ((forcedSet p \ B).card+1+k) ↔ Gap p (grounded A l) k := by
  have valid : Shore.page A l∈Shore.dom := uniformCompactDomain_own A l
  dsimp only
  rw [Nat.add_assoc,Nat.add_comm 1 k,first_part valid (Shore.no real) base]
  exact (hold_head real high fallback).gap k

theorem early (real : Shore.real A l) (high : 131072≤(Shore.page A l).length)
    (fallback : Default H) (base : B⊆forcedSet (Shore.page A l))
    (low : k≤(forcedSet (Shore.page A l) \ B).card+1) :
    ¬Gap (Shore.page A l) B k := by
  let p := Shore.page A l
  have valid : p∈Shore.dom := uniformCompactDomain_own A l
  have no : p∉Shore.Q := Shore.no real
  obtain ⟨T,core⟩ := core_exists valid no
  rcases low.eq_or_lt with eq|less
  · rw [eq]
    exact fun g => no_zero ((after_head real high fallback base 0).mp g)
  have fit : k≤(forcedSet p \ B).card := Nat.le_of_lt_succ less
  obtain ⟨C,only⟩ := Head.real_test real high
  obtain ⟨tiny,_,avoid,_⟩ := names_or_one (C:=C) only core
  have enough := upper valid no (base.trans (forced_checks _)) tiny avoid
    (Disjoint.mono_right base avoid) fit
  exact fun g => g.2 ((pack_iff core).mpr enough)

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.first_part
#print axioms CoastlineQ.Own.Cube.Observation.hold_head
#print axioms CoastlineQ.Own.Cube.Observation.after_head
#print axioms CoastlineQ.Own.Cube.Observation.early
