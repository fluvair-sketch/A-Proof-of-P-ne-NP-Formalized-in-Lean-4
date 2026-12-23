import OwnCubeObservationCount

/-! The last quantifier exchange. Retaining a fixed choice on
every extra singleton is equivalent to realizing the whole core.
Every smaller test family may still be feasible. -/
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
    {U V T : Finset W}

local notation "o" => Weave.OddCube.origin

def unseen (b : Board E) (e : Corner ↪ Slot E) (T : Finset W) := T \ visible b e
def retained (s : Record q A l b) (e : Corner ↪ Slot E) (f : Rule s.Early) :=
  SecondExchange.total K15Code.f (Plate.result s e f)=1

theorem smaller (sub : U⊆V) : free s e f V⊆free s e f U :=
  monotone s e f (Finset.union_subset_union (Finset.Subset.refl _) sub)

theorem every_row (U : Finset W) (L : Corner → W) :
    L∈free s e f U ↔ L∈free s e f ∅ ∧ ∀ z∈U, L∈free s e f {z} := by
  constructor
  · intro valid
    exact ⟨smaller s e f (Finset.empty_subset _) valid,fun _ h =>
      smaller s e f (Finset.singleton_subset_iff.mpr h) valid⟩
  rintro ⟨base,all⟩
  exact ⟨base.1,fun i => ⟨(base.2 i).1,fun z m =>
    ((all z m).2 i).2 z (Finset.mem_singleton_self _)⟩⟩

theorem last_set (T : Finset W) : free s e f (unseen b e T) = free s e f T := by
  apply Set.Subset.antisymm
  · apply monotone
    intro z h
    by_cases v : z∈visible b e
    · exact Finset.mem_union_left _ v
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp h).resolve_left v,v⟩)
  exact smaller s e f Finset.sdiff_subset

def Common (T : Finset W) :=
  ∃ L, L∈free s e f ∅ ∧ ∀ z∈unseen b e T, L∈free s e f {z}

def UpTo (T : Finset W) (k : ℕ) :=
  ∀ S : Finset W, S⊆unseen b e T → S.card≤k → (free s e f S).Nonempty

variable (real : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (last : e o=s.last) (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (out : Output m q (Shore.page A l) n T)
include real big last law out

theorem common_iff : Common s e f T ↔ retained s e f := by
  have eq : Common s e f T ↔ (free s e f (unseen b e T)).Nonempty :=
    exists_congr fun _ => (every_row s e f _ _).symm
  rw [eq,last_set]
  exact exact_core s e f real big last law out.final.core

theorem residual (sub : U⊆T) :
    (free s e f U).Nonempty ↔ retained s e f ∨ ∃ z∈unseen b e T, z∉U := by
  by_cases ok : retained s e f
  · have may := (exact_core s e f real big last law out.final.core).mpr ok
    obtain ⟨L,fits⟩ := may
    exact iff_of_true ⟨L,smaller s e f sub fits⟩ (Or.inl ok)
  have hit := Plate.active s e f big last law ok
  rw [or_iff_right ok,nonempty s e f law hit out sub]
  constructor
  · rintro ⟨z,m,off⟩
    exact ⟨z,Finset.mem_sdiff.mpr ⟨m,fun h => off (Finset.mem_union_left _ h)⟩,
      fun h => off (Finset.mem_union_right _ h)⟩
  rintro ⟨z,m,h⟩
  obtain ⟨a,v⟩ := Finset.mem_sdiff.mp m
  exact ⟨z,a,fun k => (Finset.mem_union.mp k).elim v h⟩

theorem threshold (k : ℕ) :
    UpTo s e f T k ↔ retained s e f ∨ k<(unseen b e T).card := by
  constructor
  · intro all
    by_cases small : k<(unseen b e T).card
    · exact Or.inr small
    have test := all _ (Finset.Subset.refl _) (le_of_not_gt small)
    have pair := (residual s e f real big last law out Finset.sdiff_subset).mp test
    exact Or.inl (pair.resolve_right (fun ⟨_,m,h⟩ => h m))
  intro option S u l
  apply (residual s e f real big last law out (u.trans Finset.sdiff_subset)).mpr
  rcases option with already|low
  · exact .inl already
  exact .inr (Finset.not_subset.mp (fun v => (l.trans_lt low).not_ge (Finset.card_le_card v)))

theorem separation (off : ¬retained s e f) (x y : W) (u : x∈unseen b e T)
    (v : y∈unseen b e T) (apart : x≠y) :
    let A := free s e f ((unseen b e T).erase x)
    let B := free s e f ((unseen b e T).erase y)
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B := by
  have each (r) (h : r∈unseen b e T) :
      (free s e f ((unseen b e T).erase r)).Nonempty :=
    (residual s e f real big last law out
      ((Finset.erase_subset r (unseen b e T)).trans Finset.sdiff_subset)).mpr
      (.inr ⟨r,h,Finset.notMem_erase _ _⟩)
  refine ⟨each _ u,each _ v,Set.disjoint_left.mpr ?_⟩
  intro L a b'
  have total : (unseen b e T).erase x ∪ (unseen b e T).erase y = unseen b e T := by
    ext z
    simp only [Finset.mem_union,Finset.mem_erase]
    by_cases q : z=x
    · subst z;simp [apart]
    simp [q]
  have universal : L∈free s e f (unseen b e T) := by
    rw [←total,union]
    exact ⟨a,b'⟩
  rw [last_set] at universal
  exact off ((exact_core s e f real big last law out.final.core).mp ⟨L,universal⟩)

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.common_iff
#print axioms CoastlineQ.Own.Cube.Observation.residual
#print axioms CoastlineQ.Own.Cube.Observation.threshold
#print axioms CoastlineQ.Own.Cube.Observation.separation
