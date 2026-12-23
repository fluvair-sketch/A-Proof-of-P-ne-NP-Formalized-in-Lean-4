import OwnCubeObservationProgram

/-! On one native page the admissible outputs are measured by
the original cubic allowance. A row is forced by a collection
of tests when no short code can pass it together with them. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {p c d r : W} {S T : Finset W}

def Checks (p : W) : Finset W := Classical.choose (pool (Shore.width p))
theorem checks : r ∈ Checks p ↔ r.length = Shore.width p :=
  Classical.choose_spec (pool (Shore.width p)) _

def misses (p c : W) : Finset W :=
  (Checks p).filter fun z => ¬demand p c z

theorem missed : r∈misses p c ↔ r.length=Shore.width p ∧ ¬demand p c r := by
  rw [misses,Finset.mem_filter,checks]

theorem covers : c∈cover p S ↔ agrees p c S.toList := by
  simp only [cover,Set.mem_ofPred_eq,agrees,Finset.mem_toList]

theorem restriction (sub : S⊆T) (h : c∈cover p T) : c∈cover p S :=
  ⟨h.1,fun _ m => h.2 _ (sub m)⟩

theorem excludes (core : Core p T) (fee : c.length≤p.length^3) :
    ∃ z∈T, z∈misses p c := by
  by_contra! none
  exact core.whole ⟨c,fee,fun z m => Classical.byContradiction
    (fun bad => none _ (Finset.mem_toList.mp m)
      (missed.mpr ⟨core.typed _ (Finset.mem_toList.mp m),bad⟩))⟩

/-- A minimum, in the inclusion order, not just a minimal element.
The charge and the short word are fixed throughout. -/
def Least (p : W) (S : Finset W) (c : W) :=
  c∈cover p S ∧ ∀ d∈cover p S, misses p c ⊆ misses p d

def Certificate (p : W) (S : Finset W) (c : W) :=
  ∀ z∈misses p c, ∃ T, Core p T ∧ z∈T ∧ T.erase z ⊆ S

theorem certifies (typed : S⊆Checks p) (ok : c∈cover p S) :
    Least p S c ↔ Certificate p S c := by
  constructor
  · intro best z bad
    have fail : ¬ fits p (insert z S) := by
      rintro ⟨d,w⟩
      have all := covers.mpr w
      have part := restriction (Finset.subset_insert z S) all
      exact (missed.mp (best.2 d part bad)).2 (all.2 _ (Finset.mem_insert_self ..))
    have valid : insert z S ⊆ Checks p := Finset.insert_subset (checks.mpr (missed.mp bad).1) typed
    obtain ⟨T,sub,core⟩ := inside_core (fun _ h => checks.mp (valid h)) fail
    have rest : T.erase z ⊆ S :=
      fun _ h => (Finset.mem_insert.mp (sub (Finset.mem_erase.mp h).2)).resolve_left
        (Finset.mem_erase.mp h).1
    refine ⟨T,core,?_,rest⟩
    by_contra off
    rw [Finset.erase_eq_of_notMem off] at rest
    exact core.whole ⟨c,covers.mp (restriction rest ok)⟩
  intro locus
  refine ⟨ok,fun d yes z bad => ?_⟩
  obtain ⟨T,core,hz,part⟩ := locus z bad
  obtain ⟨r,m,wrong⟩ := excludes core yes.1
  by_cases eq : r=z
  · exact eq ▸ wrong
  exact ((missed.mp wrong).2 (yes.2 r (part (Finset.mem_erase.mpr ⟨eq,m⟩)))).elim

theorem private_core (ok : Least p S c) (typed : S⊆Checks p) (bad : r∈misses p c) :
    ∃ T, Core p T ∧ T∩misses p c={r} ∧ T.erase r⊆S ∧ T.card≤S.card+1 := by
  obtain ⟨T,core,h,sub⟩ := (certifies typed ok.1).mp ok r bad
  refine ⟨T,core,?_,sub,?_⟩
  · ext z
    rw [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨a,b⟩
      exact Classical.byContradiction fun ne =>
        (missed.mp b).2 (ok.1.2 _ (sub (Finset.mem_erase.mpr ⟨ne,a⟩)))
    rintro rfl
    exact ⟨h,bad⟩
  rw [←Finset.card_erase_add_one h]
  exact Nat.succ_le_succ (Finset.card_le_card sub)

theorem minimal (typed : S⊆Checks p) (ok : Least p S c) : Plate.Minimal p (misses p c) := by
  refine ⟨fun _ core => excludes core ok.1.1,fun U small meet => ?_⟩
  obtain ⟨r,bad,out⟩ := Finset.not_subset.mp small.2
  obtain ⟨T,core,only,_,_⟩ := private_core ok typed bad
  obtain ⟨z,m,inside⟩ := meet T core
  have hit : z∈T∩misses p c := Finset.mem_inter.mpr ⟨m,small.1 inside⟩
  rw [only,Finset.mem_singleton] at hit
  exact out (hit ▸ inside)

theorem unique_loss (a : Least p S c) (b : Least p S d) : misses p c = misses p d :=
  Finset.Subset.antisymm (a.2 _ b.1) (b.2 _ a.1)

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.certifies
#print axioms CoastlineQ.Own.Cube.Observation.private_core
#print axioms CoastlineQ.Own.Cube.Observation.minimal
