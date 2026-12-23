import OwnCubeObservationLock
import OwnCubeObservationSearch

/-! The first possible commitment on a negative page is one
test before a smallest obstruction, provided there is a globally
mandatory row. The preparatory tests may include an arbitrary
fixed part of the chosen obstruction. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

open Inspect
variable {p c z : W} {V B T : Finset W} {S L : List W} {k d : ℕ}

def Shortest (p : W) (T : Finset W) := Core p T ∧ ∀ U, Core p U → T.card≤U.card

theorem exists_shortest (g : Core p T) : ∃ K, Shortest p K := by
  let A := (Checks p).powerset.filter (Core p)
  have mem (U) (h : Core p U) : U∈A :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ m => checks.mpr (h.typed _ m)),h⟩
  obtain ⟨K,m,least⟩ := Finset.exists_min_image A Finset.card ⟨T,mem T g⟩
  exact ⟨K,(Finset.mem_filter.mp m).2,fun U h => least _ (mem U h)⟩

theorem lower (small : Shortest p T) (typed : B⊆Checks p) (best : Least p B c) :
    T.card≤B.card+1 := by
  obtain ⟨r,_,bad⟩ := excludes small.1 best.1.1
  obtain ⟨K,g,_,_,size⟩ := private_core best typed bad
  exact (small.2 K g).trans size

theorem frontier (small : Shortest p T) (f : Fault p c z)
    (fixed : V⊆T) (hole : z∉V) :
    let U := T.erase z
    V⊆U ∧ U.card+1=T.card ∧ Least p U c ∧
    (∀ B⊆Checks p, ∀ d, Least p B d → U.card≤B.card) ∧
    (∀ B⊆Checks p, B.card<U.card → live p B=Checks p) := by
  have inT := (compulsory f).2 _ small.1
  have one := Finset.card_erase_add_one inT
  refine ⟨fun _ v => Finset.mem_erase.mpr ⟨fun e => hole (e ▸ v),fixed v⟩,
    one,mandatory_last small.1 f,?_,?_⟩
  · intro B sub d best
    have le := lower small sub best
    change (T.erase z).card≤B.card
    omega
  intro B typed room
  apply Finset.Subset.antisymm (Finset.filter_subset ..)
  intro r m
  refine Finset.mem_filter.mpr ⟨m,?_⟩
  by_contra bad
  obtain ⟨K,sub,core⟩ := inside_core (fun _ a =>
    checks.mp (Finset.insert_subset m typed a)) bad
  have bound := (small.2 K core).trans ((Finset.card_le_card sub).trans
    (Finset.card_insert_le r B))
  change B.card<(T.erase z).card at room
  omega

theorem threshold_iff (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (fixed : V⊆forcedSet p) (miss : ¬forcedSet p⊆V) (k : ℕ) :
    (∃ B⊆Checks p, V⊆B ∧ B.card≤k ∧ ∃ c, Least p B c) ↔
      ∃ T, Core p T ∧ T.card≤k+1 := by
  obtain ⟨T,core⟩ := core_exists valid no
  obtain ⟨K,s⟩ := exists_shortest core
  constructor
  · rintro ⟨B,h,_,le,c,b⟩
    exact ⟨K,s.1,(lower s h b).trans (Nat.succ_le_succ le)⟩
  rintro ⟨U,g,le⟩
  obtain ⟨r,m,off⟩ := Finset.not_subset.mp miss
  obtain ⟨c,f⟩ := (mandatory_iff valid no).mp (member.mp m)
  obtain ⟨part,one,best,_⟩ := frontier s f (fixed.trans (all_cores s.1)) off
  refine ⟨K.erase r,fun _ h => checks.mpr (s.1.typed _ (Finset.mem_erase.mp h).2),
    part,?_,c,best⟩
  exact Nat.le_of_succ_le_succ (one.trans_le ((s.2 _ g).trans le))

theorem no_shortcut {i t : ℕ} {M : TM i} {F : W → W} {U : ℕ → ℕ}
    (pick : chooses F) (run : M.ComputesInTime F U)
    (done : Finished M F p S t) (small : Shortest p T)
    (gap : unread M p S t) :
    T.card≤(observed M p S t).card+1 :=
  (near pick run done small.1 gap).count _ small.2

theorem last_step (small : Shortest p T) (f : Fault p c z)
    (prefixSet : L.toFinset=T.erase z) :
    Commit p L k c ∧ ∀ B⊆Checks p, B.card+1<T.card → ¬∃ d, Least p B d := by
  have best := mandatory_last small.1 f
  rw [←prefixSet] at best
  refine ⟨best.always _,fun B typed room => ?_⟩
  rintro ⟨d,good⟩
  exact room.not_ge (lower small typed good)

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.exists_shortest
#print axioms CoastlineQ.Own.Cube.Observation.frontier
#print axioms CoastlineQ.Own.Cube.Observation.threshold_iff
#print axioms CoastlineQ.Own.Cube.Observation.no_shortcut
#print axioms CoastlineQ.Own.Cube.Observation.last_step
