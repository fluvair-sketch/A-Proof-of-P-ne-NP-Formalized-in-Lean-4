import OwnCubePlateTime

/-! The price is per original code. The permitted exception set
is common to all eight candidates and may not be read as advice by
the original global algorithm. A single code can be used for all
activated slots. -/
namespace CoastlineQ.Own.Cube.Plate
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {j E l : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {b : Board E} {p z c : W} {S : Finset W}

def Hits (p : W) (S : Finset W) := ∀ T, Core p T → ∃ r∈T, r∈S
def Outside (p c : W) (S : Finset W) :=
  c.length≤p.length^3 ∧ ∀ z, z∉S → demand p c z

theorem hits (valid : p∈Shore.dom) :
    Hits p S ↔ ∃ c, Outside p c S := by
  constructor
  · intro meet
    obtain ⟨V,mem⟩ := pool (Shore.width p)
    have fit : fits p (V \ S) := by
      by_contra fail
      obtain ⟨T,sub,core⟩ := inside_core
        (fun r a => (mem r).mp (Finset.mem_sdiff.mp a).1) fail
      obtain ⟨r,h,t⟩ := meet T core
      exact (Finset.mem_sdiff.mp (sub h)).2 t
    obtain ⟨c,fee,hold⟩ := fit
    refine ⟨c,fee,fun z off => ?_⟩
    by_cases w : z.length=Shore.width p
    · exact hold _ (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨(mem z).mpr w,off⟩))
    obtain ⟨_,contract⟩ := Shore.contract
    exact contract.off _ _ _ valid w
  rintro ⟨c,fee,hold⟩ T core
  by_contra! disjoint
  exact core.whole ⟨c,fee,fun z m => hold z (disjoint _ (Finset.mem_toList.mp m))⟩

theorem single_hit (valid : p∈Shore.dom) (no : p∉Shore.Q) :
    Hits p {z} ↔ z∈forcedSet p := by
  constructor
  · intro touch
    have all (T) (core : Core p T) : z∈T := by
      obtain ⟨y,m,v⟩ := touch T core
      exact (Finset.mem_singleton.mp v) ▸ m
    obtain ⟨T,core⟩ := core_exists valid no
    exact member.mpr ⟨core.typed _ (all _ core),all⟩
  exact fun must T core => ⟨z,all_cores core must,Finset.mem_singleton_self _⟩

theorem empty_hit {T : Finset W} (core : Core p T) : ¬Hits p ∅ := by
  intro h
  obtain ⟨z,_,m⟩ := h T core
  exact Finset.notMem_empty z m

variable (s : Record q A l b) (e : Corner ↪ Slot E) (f : Rule s.Early)
local notation "o" => Weave.OddCube.origin

def Replays (S : Finset W) (C : Corner → W) :=
  let P := Select.packet A l
  let p := Shore.page A l
  ∀ i, (C i).length≤p.length^3 ∧
    ∀ z, z∉S → (demand p (C i) z ↔ Pinned.GoodAt P (diagonal P f (s.code (e i))) z)

def Recover (S : Finset W) := ∃ C, Replays s e f S C

def route (c : W) (i : Corner) :=
  if Passes (Select.packet A l) f (s.code (e i)) then c else (s.code (e i)).encode

theorem replay (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (available : Outside (Shore.page A l) c S) :
    Replays s e f S (route s e f c) := by
  intro i
  rw [route]
  split
  · next all => exact ⟨available.1,fun z off => iff_of_true (available.2 z off) (all z)⟩
  next denied =>
    have same := (unaltered law (s.correct (e i)) (s.wf _)).mpr denied
    exact ⟨(s.correct _).1,fun z _ => same z⟩

theorem stable (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (big : 4096≤(Shore.page A l).length) (last : e o=s.last)
    (unchanged : result s e f = original s e) :
    Replays s e f S (fun i => (s.code (e i)).encode) := by
  have never := (kept_iff s e big last law).mp (unchanged.trans (before s e))
  intro i
  have le : s.clock (e i)≤s.clock s.last := by
    by_cases a : e i=s.last
    · rw [a]
    exact (s.latest _ a).le
  have reject := mt (Level.rises big law (event s (e i)) (event s s.last) le) never
  exact ⟨(s.correct _).1,fun z _ => (unaltered law (s.correct _) (s.wf _)).mpr reject z⟩

theorem criterion (real : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (last : e o=s.last) (law : Reliable (Select.packet A l) (Shore.page A l).length f) :
    Recover s e f S ↔ SecondExchange.total K15Code.f (result s e f)=1 ∨ Hits (Shore.page A l) S := by
  have v : Shore.page A l∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own A l
  obtain ⟨ρ,contract⟩ := Shore.contract
  have unit := (exit_iff s e real big last law contract).1
  rw [unit]
  constructor
  · rintro ⟨C,paid⟩
    by_cases same : result s e f = original s e
    · exact .inl same
    have positive : Passes (Select.packet A l) f (s.code (e o)) := by
      rw [last]
      apply Classical.byContradiction
      exact fun fail => same (((kept_iff s e big last law).mpr fail).trans (before s e).symm)
    exact .inr ((hits v).mpr ⟨C o,(paid o).1,
      fun z off => ((paid o).2 z off).mpr (positive z)⟩)
  rintro (kept|all)
  · exact ⟨_,stable s e f law big last kept⟩
  obtain ⟨c,price⟩ := (hits v).mp all
  exact ⟨_,replay s e f law price⟩

end
end CoastlineQ.Own.Cube.Plate
#print axioms CoastlineQ.Own.Cube.Plate.hits
#print axioms CoastlineQ.Own.Cube.Plate.single_hit
#print axioms CoastlineQ.Own.Cube.Plate.criterion
