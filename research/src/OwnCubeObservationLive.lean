import OwnCubeObservationArchive

/-! The possible next tests are the rows that can be added
without destroying simultaneous satisfiability. Retaining a single
answer on all legal continuations is itself a native feasibility
test. No hidden rows are supplied to the running machine. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {p c d z : W} {B T : Finset W} {S : List W} {k : ℕ}

def live (p : W) (B : Finset W) := (Checks p).filter fun z => fits p (insert z B)
theorem live_iff : z∈live p B ↔ z∈Checks p ∧ ∃ d∈cover p B, demand p d z := by
  rw [live,Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,restriction (Finset.subset_insert z B) (covers.mpr h),
      (covers.mpr h).2 _ (Finset.mem_insert_self ..)⟩
  rintro ⟨d,h,yes⟩
  refine ⟨d,covers.mp ⟨h.1,fun r m => ?_⟩⟩
  rcases Finset.mem_insert.mp m with rfl|m
  · exact yes
  exact h.2 _ m

theorem union_live : Least p B c ↔ c∈cover p (B∪live p B) := by
  constructor
  · intro least
    refine ⟨least.1.1,fun z inS => ?_⟩
    rcases Finset.mem_union.mp inS with old|future
    · exact least.1.2 _ old
    obtain ⟨w,d,h,yes⟩ := live_iff.mp future
    exact Classical.byContradiction fun bad =>
      (missed.mp (least.2 d h (missed.mpr ⟨checks.mp w,bad⟩))).2 yes
  intro full
  refine ⟨restriction Finset.subset_union_left full,fun d h z bad => ?_⟩
  obtain ⟨w,no⟩ := missed.mp bad
  refine missed.mpr ⟨w,fun yes => no (full.2 _ (Finset.mem_union_right _ ?_))⟩
  exact live_iff.mpr ⟨checks.mpr w,d,h,yes⟩

/-- All tails of the specified length with a valid solution. -/
def Commit (p : W) (S : List W) (k : ℕ) (c : W) :=
  ∀ R : List W, R.length=k → widthOK p R → (∃ d, agrees p d (S++R)) →
    agrees p c (S++R)

theorem Least.always (h : Least p S.toFinset c) (k : ℕ) : Commit p S k c := by
  rintro R _ typed ⟨d,ok⟩
  have full := union_live.mp h
  have old : d∈cover p S.toFinset :=
    from_list.mpr ⟨ok.1,fun r m => ok.2 r (List.mem_append_left _ m)⟩
  refine ⟨full.1,fun r m => full.2 r ?_⟩
  rcases List.mem_append.mp m with a|a
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr a)
  exact Finset.mem_union_right _ (live_iff.mpr
    ⟨checks.mpr (typed r a),d,old,ok.2 _ (List.mem_append_right _ a)⟩)

theorem commit_iff (pos : 0<k) (openRow : (live p S.toFinset).Nonempty) :
    Commit p S k c ↔ Least p S.toFinset c := by
  refine ⟨fun promise => union_live.mpr ?_,fun best => best.always k⟩
  have add (z) (m : z∈live p S.toFinset) : c∈cover p S.toFinset ∧ demand p c z := by
    obtain ⟨w,d,ok,yes⟩ := live_iff.mp m
    have eq (r) (mem : r∈List.replicate k z) : r=z := (List.mem_replicate.mp mem).2
    have typed : widthOK p (List.replicate k z) := fun r mem => (eq r mem).symm ▸ checks.mp w
    have passes : agrees p d (S++List.replicate k z) := by
      refine ⟨ok.1,fun r a => ?_⟩
      rcases List.mem_append.mp a with h|h
      · exact ok.2 _ (List.mem_toFinset.mpr h)
      exact (eq _ h).symm ▸ yes
    have get := promise _ (List.length_replicate ..) typed ⟨d,passes⟩
    exact ⟨from_list.mpr ⟨get.1,fun _ u => get.2 _ (List.mem_append_left _ u)⟩,
      get.2 _ (List.mem_append_right _ (List.mem_replicate.mpr ⟨pos.ne',rfl⟩))⟩
  obtain ⟨r,m⟩ := openRow
  have first := (add r m).1
  exact ⟨first.1,fun z member =>
    (Finset.mem_union.mp member).elim (first.2 z) (fun h => (add z h).2)⟩

theorem two_left (core : Core p T) (sub : B⊆T) (many : B.card+2≤T.card) :
    T⊆live p B ∧ ¬∃ c, Least p B c := by
  have all : T⊆live p B := by
    intro z m
    have inc := Finset.insert_subset m sub
    have small := (Finset.card_insert_le z B).trans_lt (by omega : B.card+1<T.card)
    exact Finset.mem_filter.mpr ⟨checks.mpr (core.typed _ m),
      core.face _ ⟨inc,fun back => small.not_ge (Finset.card_le_card back)⟩⟩
  refine ⟨all,?_⟩
  rintro ⟨c,yes⟩
  exact core.whole ⟨c,covers.mp (restriction (all.trans Finset.subset_union_right)
    (union_live.mp yes))⟩

theorem forbidden (typed : B⊆Checks p) :
    (¬∃ c, Least p B c) ↔ ∃ T, Core p T ∧ T⊆B∪live p B := by
  constructor
  · intro no
    have ill : ¬fits p (B∪live p B) := fun ⟨c,m⟩ => no ⟨c,union_live.mpr (covers.mpr m)⟩
    obtain ⟨T,s,h⟩ := inside_core (fun _ a => checks.mp
      (Finset.union_subset typed (show live p B ⊆ Checks p from Finset.filter_subset ..) a)) ill
    exact ⟨T,h,s⟩
  rintro ⟨T,core,sub⟩ ⟨c,least⟩
  exact core.whole ⟨c,covers.mp (restriction sub (union_live.mp least))⟩

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.union_live
#print axioms CoastlineQ.Own.Cube.Observation.commit_iff
#print axioms CoastlineQ.Own.Cube.Observation.two_left
#print axioms CoastlineQ.Own.Cube.Observation.forbidden
