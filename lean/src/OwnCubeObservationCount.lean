import OwnCubeObservation

/-! Count actual records, without counting an arbitrary raw code
more than once. An entry is available exactly until its own row
becomes visible. This does not bound the number of raw encodings. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {j E l n : ℕ} {m : Machines} {q : Process m} {A : TM j} {b : Board E}
    (s : Record q A l b) (e : Corner ↪ Slot E) (f : Rule s.Early)
    {p : W} {U T : Finset W}

local notation "o" => Weave.OddCube.origin

def code (q : Process m) (p : W) (i : Fin n) := Trail.answer q.writer.fn q.reader.fn p i.val
def row (q : Process m) (p : W) (i : Fin n) := Trail.failure q.writer.fn q.reader.fn p i.val

def remainingRounds (n : ℕ) (U : Finset W) :=
  (Finset.univ : Finset (Fin n)).filter (fun i =>
    route s e f (code q (Shore.page A l) i)∈free s e f U)

theorem entry_iff (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (hit : Passes (Select.packet A l) f (s.code (e o)))
    (out : Output m q (Shore.page A l) n T) (sub : U⊆T) (i : Fin n) :
    i∈remainingRounds s e f n U ↔ row q (Shore.page A l) i∉visible b e ∪ U := by
  let p := Shore.page A l
  have record : Alone p T (code q p i) (row q p i) := (out.final.rows _ i.isLt).2.1
  have inT := Finset.union_subset (belongs s e out.final.core) sub
  rw [remainingRounds,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  constructor
  · intro old here
    have pass := project s e f hit old
    rw [route,ite_eq_left hit] at pass
    exact (record.2.2 _ record.1).mpr rfl (pass.2 _ here)
  intro off
  apply realize s e f law
  refine ⟨record.2.1,fun z m => ?_⟩
  exact (record.at_row _ (inT m)).mpr (fun eq => off (eq ▸ m))

theorem rows (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (hit : Passes (Select.packet A l) f (s.code (e o)))
    (out : Output m q (Shore.page A l) n T) (sub : U⊆T) :
    (remainingRounds s e f n U).image (row q (Shore.page A l)) = T \ (visible b e ∪ U) := by
  ext z
  rw [Finset.mem_image,Finset.mem_sdiff]
  constructor
  · rintro ⟨i,k,rfl⟩
    exact ⟨(out.final.rows _ i.isLt).2.1.1,(entry_iff s e f law hit out sub i).mp k⟩
  rintro ⟨m,off⟩
  obtain ⟨i,h,eq⟩ := out.final.appears.mp m
  refine ⟨⟨i,h⟩,(entry_iff s e f law hit out sub _).mpr ?_,eq⟩
  exact fun z => off (eq ▸ z)

def listings (n : ℕ) (U : Finset W) :=
  (remainingRounds s e f n U).image (fun i => route s e f (code q (Shore.page A l) i))

theorem count (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (hit : Passes (Select.packet A l) f (s.code (e o)))
    (out : Output m q (Shore.page A l) n T) (sub : U⊆T) :
    (listings s e f n U).card+(visible b e∪U).card=T.card := by
  have inj : Function.Injective (fun i : Fin n => route s e f (code q (Shore.page A l) i)) := by
    intro i j eq
    have same := congrFun eq o
    dsimp only at same
    rw [route,route,ite_eq_left hit,ite_eq_left hit] at same
    exact out.fresh same
  have unique : Function.Injective (row (n:=n) q (Shore.page A l)) := out.final.different
  have size := congrArg Finset.card (rows s e f law hit out sub)
  rw [Finset.card_image_of_injective _ unique] at size
  rw [listings,Finset.card_image_of_injective _ inj,size]
  exact Finset.card_sdiff_add_card_eq_card (Finset.union_subset (belongs s e out.final.core) sub)

theorem nonempty (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (hit : Passes (Select.packet A l) f (s.code (e o)))
    (out : Output m q (Shore.page A l) n T) (sub : U⊆T) :
    (free s e f U).Nonempty ↔ ∃ r∈T, r∉visible b e ∪ U := by
  constructor
  · rintro ⟨L,w⟩
    have pass := project s e f hit w
    by_contra! all
    exact out.final.core.whole ⟨_,pass.1,fun z m => pass.2 _ (all z (Finset.mem_toList.mp m))⟩
  rintro ⟨z,m,no⟩
  have mem : z∈(remainingRounds s e f n U).image (row q (Shore.page A l)) := by
    rw [rows s e f law hit out sub]
    exact Finset.mem_sdiff.mpr ⟨m,no⟩
  obtain ⟨i,hold,_⟩ := Finset.mem_image.mp mem
  exact ⟨_,(Finset.mem_filter.mp hold).2⟩

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.rows
#print axioms CoastlineQ.Own.Cube.Observation.count
#print axioms CoastlineQ.Own.Cube.Observation.nonempty
