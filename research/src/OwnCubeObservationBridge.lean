import OwnCubeObservationJoin

/-! A distinction between two statements on the same retained
core. Every proper family of extra observations can be met, even
using the actual archive. One simultaneous choice requires the
original plate to retain the unit reading. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open PNP.Weaving (Supply)
open scoped Classical
noncomputable section

variable {j E l n : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {b : Board E} (s : Record q A l b) (e : Corner ↪ Slot E)
    {T : Finset W}

local notation "o" => Weave.OddCube.origin

def Together (T : Finset W) :=
  let P := Select.packet A l
  ∃ f : Rule s.Early, Reliable P (Shore.page A l).length f ∧
    (∀ i : s.Early, Pinned.GoodAt P (mix P f s.earlier) (b.row i)) ∧ Common s e f T

theorem same_obligation (real : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (last : e o=s.last) (out : Output m q (Shore.page A l) n T) :
    Together s e T ↔ Restored s e := by
  constructor
  · rintro ⟨f,law,success,all⟩
    exact ⟨f,law,success,(common_iff s e f real big last law out).mp all⟩
  rintro ⟨f,law,success,unit⟩
  exact ⟨f,law,success,(common_iff s e f real big last law out).mpr unit⟩

structure Boundary (s : Record q A l b) (e : Corner ↪ Slot E) (f : Rule s.Early)
    (n : ℕ) (T : Finset W) : Prop where
  count : ∀ U⊆unseen b e T, (listings s e f n U).card+U.card+8=n
  possible : ∀ U⊆unseen b e T,
    (free s e f U).Nonempty ↔ ∃ r∈unseen b e T, r∉U
  limit : ∀ k, UpTo s e f T k ↔ k<(unseen b e T).card
  opposite : ∀ U⊆unseen b e T, ∀ V⊆unseen b e T, free s e f V⊆free s e f U ↔ U⊆V
  conflict : ∀ x∈unseen b e T, ∀ y∈unseen b e T, x≠y →
    let X := free s e f ((unseen b e T).erase x)
    let Y := free s e f ((unseen b e T).erase y)
    X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y
  no_common : ¬Common s e f T

theorem boundary (real : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (last : e o=s.last) (out : Output m q (Shore.page A l) n T)
    (f : Rule s.Early) (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (fixed : ∀ i : s.Early, Pinned.GoodAt (Select.packet A l)
      (mix (Select.packet A l) f s.earlier) (b.row i)) :
    Boundary s e f n T := by
  have lost : ¬retained s e f := fun unchanged =>
    must_turn s e big last ⟨f,law,fixed,unchanged⟩
  have present := Plate.active s e f big last law lost
  refine ⟨?_,?_,?_,?_,fun x u y v ne => separation s e f real big last law out lost x y u v ne,
    mt (common_iff s e f real big last law out).mp lost⟩
  · intro U sub
    have part : U⊆T := sub.trans Finset.sdiff_subset
    have dis : Disjoint (visible b e) U :=
      Finset.disjoint_left.mpr fun _ on m => (Finset.mem_sdiff.mp (sub m)).2 on
    have size := count s e f law present out part
    rw [Finset.card_union_of_disjoint dis,eight,out.final.time] at size
    omega
  · intro U sub
    exact (residual s e f real big last law out (sub.trans Finset.sdiff_subset)).trans
      (or_iff_right lost)
  · intro k
    exact (threshold s e f real big last law out k).trans (or_iff_right lost)
  intro U a V c
  refine ⟨fun h => ?_,fun sub => smaller s e f sub⟩
  have unionSub := (exact_order s e f law present out.final.core
    (a.trans Finset.sdiff_subset) (c.trans Finset.sdiff_subset)).mp h
  intro r m
  exact (Finset.mem_union.mp (unionSub (Finset.mem_union_right _ m))).resolve_left
    (Finset.mem_sdiff.mp (a m)).2

variable {a : Supply} {u K : ℕ} {G : W → W} {x : Qualified m.A}
    {b : Board (3*u)} {y : W} {s : Record q m.A x.val b}
    {e : Corner ↪ Slot (3*u)} {d : Dialogue Bool (2^(3*u)-1) 0}

theorem aligned (g : Aligned a m q G K u x b y n T s e d)
    (big : 4096≤(Shore.page m.A x.val).length) :
    (unseen b e T).card+8=n ∧ 2≤(unseen b e T).card ∧
    (Together s e T ↔ Restored s e) ∧
    ∃ f : Rule s.Early,
      Reliable (Select.packet m.A x.val) (Shore.page m.A x.val).length f ∧
      Solves (Select.packet m.A x.val) T f s.earlier ∧ Boundary s e f n T ∧
      UpTo s e f T ((unseen b e T).card-1) ∧ ¬Common s e f T := by
  have out := g.stage.trail
  have size : (unseen b e T).card+8=n := by
    have eq := Finset.card_sdiff_add_card_eq_card (belongs s e out.final.core)
    rw [eight,out.final.time] at eq
    exact eq
  have many : 2≤(unseen b e T).card := by
    obtain ⟨bound,less⟩ := g.stage.entries
    have high := Fintype.card_le_of_injective _ e.injective
    have eight' : Fintype.card Corner=8 := by simp [Corner,Fintype.card_prod,Fintype.card_bool]
    rw [eight',Fintype.card_fin] at high
    omega
  obtain ⟨ρ,test⟩ := Shore.contract
  obtain ⟨i⟩ := g.stage.early
  have opts := g.stage.cases ρ test i true false
  obtain ⟨f,law,yes,_⟩ := opts.1.mpr (by simp)
  have hold := yes.mp rfl
  have all := boundary s e x.property big g.latest out f law
    (fun j => hold _ ((compulsory (s.correct j)).2 _ out.final.core))
  exact ⟨size,many,same_obligation s e x.property big g.latest out,f,law,hold,all,
    (all.limit _).mpr (by omega),all.no_common⟩

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.same_obligation
#print axioms CoastlineQ.Own.Cube.Observation.boundary
#print axioms CoastlineQ.Own.Cube.Observation.aligned
