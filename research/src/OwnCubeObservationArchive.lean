import OwnCubeObservationFallback

/-! The same committed history furnishes the optimal number of
replies through the first nonmandatory failure. Later, equality
is exactly a question about overlaps OUTSIDE the terminal core. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

namespace Archive

variable {m : Machines} {q : Process m} {p r : W} {T : Finset W} {n t k i j : ℕ}

def prior (q : Process m) (p : W) (t : ℕ) :=
  (Trail.log q.writer.fn q.reader.fn p t).tests.toFinset

def answer (q : Process m) (p : W) := Trail.answer q.writer.fn q.reader.fn p
def error (q : Process m) (p : W) := Trail.failure q.writer.fn q.reader.fn p

def batch (q : Process m) (p : W) (t k : ℕ) (i : Fin (k+1)) :=
  answer q p (t+i.val)

def OutsideOverlap (q : Process m) (p : W) (T : Finset W) (t k : ℕ) :=
  ∃ i j : Fin (k+1), i≠j ∧ ∃ z, z∉T ∧ z∈misses p (batch q p t k i) ∧
    z∈misses p (batch q p t k j)

variable (out : Output m q p n T)
include out

theorem old (ht : t≤n) (z : W) : z∈prior q p t ↔ ∃ i<t, error q p i=z := by
  rw [prior,List.mem_toFinset]
  exact out.final.mem ht

theorem old_size (ht : t≤n) : (prior q p t).card=t := by
  obtain ⟨v,sz,_⟩ := out.final.prefixAt t ht
  rw [prior,List.toFinset_card_of_nodup v.distinct,sz]

theorem baseline (ht : t ≤ i) (hi : i<n) : answer q p i∈cover p (prior q p t) := by
  refine ⟨(out.final.rows i hi).2.1.2.1,fun z seen => ?_⟩
  obtain ⟨j,earlier,rfl⟩ := (old out (ht.trans hi.le) z).mp seen
  exact Classical.byContradiction fun bad =>
    (earlier.trans_le ht).ne ((out.exact i hi j ((earlier.trans_le ht).trans hi)).mp bad)

theorem disjoint_inside (a : i<n) (b : j<n) (diff : i≠j)
    (x : r∈misses p (answer q p i)) (y : r∈misses p (answer q p j)) : r∉T := by
  intro m
  obtain ⟨u,hu,rfl⟩ := out.final.appears.mp m
  exact diff (((out.exact i a u hu).mp (missed.mp x).2).symm.trans
    ((out.exact j b u hu).mp (missed.mp y).2))

theorem off_core (range : t+k<n) :
    Book p (prior q p t) k (batch q p t k) ↔ ¬OutsideOverlap q p T t k := by
  have lt (i : Fin (k+1)) : t+i.val<n := by omega
  rw [equality out.final.core (Fintype.card_fin _)]
  constructor
  · rintro ⟨_,dis⟩ ⟨i,j,ne,_,_,x,y⟩
    exact Finset.disjoint_left.mp (dis i j ne) x y
  intro none
  refine ⟨fun i => baseline out (Nat.le_add_right ..) (lt i),fun i j ne => ?_⟩
  refine Finset.disjoint_left.mpr fun z x y => none ⟨i,j,ne,z,?_,x,y⟩
  exact disjoint_inside out (lt i) (lt j) (fun e => ne (Fin.ext (Nat.add_left_cancel e))) x y

theorem no_early_overlap (hi : i<n) (hj : j<n) (ne : i≠j)
    (early : i<(forcedSet p).card) :
    Disjoint (misses p (answer q p i)) (misses p (answer q p j)) := by
  apply Finset.disjoint_left.mpr
  intro z x y
  apply disjoint_inside out hi hj ne x y
  have mem : z=error q p i := ((out.phase _ hi).2 early).2.2 z (missed.mp x).1 |>.mp (missed.mp x).2
  rw [mem]
  exact (out.final.rows i hi).2.1.1

theorem first_extra (strict : (forcedSet p).card<n) (endAt : t+k≤(forcedSet p).card) :
    Book p (prior q p t) k (batch q p t k) ∧
    (∀ (I : Type) [Fintype I] (g : I → W), Book p (prior q p t) k g → k<Fintype.card I) ∧
    Function.Injective (batch q p t k) := by
  have lt (i : Fin (k+1)) : t+i.val<n := by omega
  refine ⟨?_,fun _ _ _ ok => ok.bound out.final.core,?_⟩
  · apply (off_core out (endAt.trans_lt strict)).mpr
    rintro ⟨i,j,ne,r,_,x,y⟩
    have diff : t+i.val≠t+j.val := fun h => ne (Fin.ext (Nat.add_left_cancel h))
    rcases lt_or_gt_of_ne diff with h|h
    · exact Finset.disjoint_left.mp (no_early_overlap out (lt i) (lt j) diff (by omega)) x y
    exact Finset.disjoint_left.mp (no_early_overlap out (lt j) (lt i) diff.symm (by omega)) y x
  intro i j same
  have eq : (⟨_,lt i⟩ : Fin n)=⟨_,lt j⟩ := out.fresh same
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

end Archive

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.Archive.off_core
#print axioms CoastlineQ.Own.Cube.Observation.Archive.first_extra
