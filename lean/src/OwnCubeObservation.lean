import OwnCubeBarrierGate

/-! The free choices at an observation are all the charged lists
which reproduce the visible grid and the extra required rows.
The observation concerns native tests, not the head of a TM. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {j E l : ℕ} {m : Machines} {q : Process m} {A : TM j} {b : Board E}
    (s : Record q A l b) (e : Corner ↪ Slot E) (f : Rule s.Early)
    {p c r : W} {U V T : Finset W} {L : Corner → W}

local notation "o" => Weave.OddCube.origin

def visible (b : Board E) (e : Corner ↪ Slot E) : Finset W :=
  Finset.univ.image (fun i => b.row (e i))

def cover (p : W) (U : Finset W) : Set W :=
  {c | c.length≤p.length^3 ∧ ∀ r∈U, demand p c r}

def free (U : Finset W) : Set (Corner → W) := {L | OnList s e f U L}

theorem visible_at (i : Corner) : b.row (e i)∈visible b e :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem eight : (visible b e).card=8 := by
  have one : Function.Injective (fun i => b.row (e i)) := b.distinct.comp e.injective
  rw [visible,Finset.card_image_of_injective _ one]
  simp [Corner,Fintype.card_prod,Fintype.card_bool]

include s in
theorem belongs (core : Core (Shore.page A l) T) : visible b e⊆T := by
  intro z h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact (compulsory (s.correct (e i))).2 _ core

theorem at_slot (good : L∈free s e f U) (i : Corner) (z : W)
    (mem : z∈visible b e ∪ U) :
    demand (Shore.page A l) (L i) z ↔
      Pinned.GoodAt (Select.packet A l) (diagonal (Select.packet A l) f (s.code (e i))) z := by
  rcases Finset.mem_union.mp mem with seen|more
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp seen
    exact (good.1 i k).trans (by rw [Plate.result,decide_eq_true_iff])
  exact (good.2 i).2 z more

theorem monotone (sub : visible b e ∪ U ⊆ visible b e ∪ V) :
    free s e f V ⊆ free s e f U := by
  intro L ok
  exact ⟨ok.1,fun i => ⟨(ok.2 i).1,fun z m =>
    at_slot s e f ok i z (sub (Finset.mem_union_right _ m))⟩⟩

theorem union : free s e f (U∪V)=free s e f U ∩ free s e f V := by
  ext L
  constructor
  · intro both
    exact ⟨monotone s e f (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left) both,
      monotone s e f (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_right) both⟩
  rintro ⟨a,b⟩
  refine ⟨a.1,fun i => ⟨(a.2 i).1,fun z m => ?_⟩⟩
  exact (Finset.mem_union.mp m).elim ((a.2 i).2 z) ((b.2 i).2 z)

theorem project (hit : Passes (Select.packet A l) f (s.code (e o)))
    (good : L∈free s e f U) :
    L o∈cover (Shore.page A l) (visible b e∪U) :=
  ⟨(good.2 o).1,fun r m => (at_slot s e f good o r m).mpr (hit r)⟩

theorem realize (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (available : c∈cover (Shore.page A l) (visible b e∪U)) :
    route s e f c∈free s e f U := by
  have eq (i : Corner) :
      (route s e f c i).length≤(Shore.page A l).length^3 ∧
      ∀ z∈visible b e∪U, demand (Shore.page A l) (route s e f c i) z ↔
        Pinned.GoodAt (Select.packet A l) (diagonal (Select.packet A l) f (s.code (e i))) z := by
    rw [route]
    split
    · next all => exact ⟨available.1,fun z h => iff_of_true (available.2 z h) (all z)⟩
    next no => exact ⟨(s.correct _).1,fun z _ =>
      (unaltered law (s.correct _) (s.wf _)).mpr no z⟩
  refine ⟨fun i k => ?_,fun i => ⟨(eq i).1,fun z h => (eq i).2 z (Finset.mem_union_right _ h)⟩⟩
  rw [Plate.result,decide_eq_true_iff]
  exact (eq i).2 _ (Finset.mem_union_left _ (visible_at e k))

theorem project_exact (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (hit : Passes (Select.packet A l) f (s.code (e o))) (U : Finset W) :
    (fun L : Corner → W => L o) '' free s e f U =
      cover (Shore.page A l) (visible b e∪U) := by
  ext c
  constructor
  · rintro ⟨L,h,rfl⟩
    exact project s e f hit h
  intro h
  exact ⟨_,realize s e f law h,show route s e f c o=c from ite_eq_left hit⟩

theorem exact_order (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (hit : Passes (Select.packet A l) f (s.code (e o)))
    (core : Core (Shore.page A l) T) (left : U⊆T) (right : V⊆T) :
    free s e f V ⊆ free s e f U ↔ visible b e ∪ U ⊆ visible b e ∪ V := by
  refine ⟨fun sub => ?_,monotone s e f⟩
  intro z old
  by_contra gap
  obtain ⟨c,fee,only⟩ := Bundle.missing core (Finset.union_subset (belongs s e core) left old)
  have allow : c∈cover (Shore.page A l) (visible b e∪V) := by
    refine ⟨fee,fun r mem => ?_⟩
    have inside := Finset.union_subset (belongs s e core) right mem
    exact Classical.byContradiction fun bad => gap (((only r inside).mp bad) ▸ mem)
  have past := project s e f hit (sub (realize s e f law allow))
  rw [route,ite_eq_left hit] at past
  exact (only z (Finset.union_subset (belongs s e core) left old)).mpr rfl (past.2 z old)

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.project_exact
#print axioms CoastlineQ.Own.Cube.Observation.exact_order
