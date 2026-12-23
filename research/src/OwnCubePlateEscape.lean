import OwnCubeTransversal
import CubeSemantic

/-! The exceptions can be counted by row names or by semantic
classes. A proper fragment of the initial-head class never suffices.
With the original scope of all short codes, partial classes in an
exception list can always be removed. -/
namespace CoastlineQ.Own.Cube.Plate
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next Feedback.Native
open Saturation hiding W
open FinalWeave.Cube
open Port PNP.Replay Bundle Context
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {j E l : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {b : Board E} {p z c : W} {S T : Finset W}

def entire (p : W) (S : Finset W) :=
  S.filter (fun r => ∀ z, Semantic.same p r z → z∈S)

theorem whole_classes (valid : p∈Shore.dom) : Hits p S ↔ Hits p (entire p S) := by
  constructor
  · intro yes
    obtain ⟨c,fee,pass⟩ := (hits valid).mp yes
    apply (hits valid).mpr
    refine ⟨c,fee,fun z outside => ?_⟩
    by_contra bad
    have inS (r : W) (n : ¬demand p c r) : r∈S := Classical.byContradiction fun off => n (pass r off)
    apply outside
    exact Finset.mem_filter.mpr ⟨inS z bad,fun y eq => inS y (mt (eq c fee).mpr bad)⟩
  intro yes U core
  obtain ⟨w,inU,h⟩ := yes U core
  exact ⟨w,inU,(Finset.mem_filter.mp h).1⟩

def Minimal (p : W) (S : Finset W) := Hits p S ∧ ∀ U, U ⊂ S → ¬Hits p U

attribute [local irreducible] Head.names

set_option maxHeartbeats 950000 in
theorem forced_class {C : RawCircuit} (hold : Head.sole A l C) (core : Core (Shore.page A l) T) :
    Minimal (Shore.page A l) (Head.names A l) := by
  have dom : Shore.page A l∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own A l
  constructor
  · intro V h
    obtain ⟨z,⟨m,home⟩,_⟩ := Head.unique hold h
    exact ⟨z,m,Head.mem.mpr home⟩
  intro U small collide
  obtain ⟨z,_,inU⟩ := ((whole_classes dom).mp collide) _ core
  obtain ⟨m,keep⟩ := Finset.mem_filter.mp inU
  have label := Head.mem.mp (small.1 m)
  exact small.2 (fun _ h => keep _ (Semantic.lift (Head.same label (Head.mem.mp h))))

set_option maxHeartbeats 850000 in
theorem names_or_one {C : RawCircuit} (hold : Head.sole A l C)
    (core : Core (Shore.page A l) T) :
    Minimal (Shore.page A l) (Head.names A l) ∧
    2^(5*(2*(Shore.page A l).length+3))≤(Head.names A l).card ∧
    Disjoint (Head.names A l) (forcedSet (Shore.page A l)) ∧
    (∀ U, Core (Shore.page A l) U → (U∩Head.names A l).card=1) := by
  obtain ⟨_,size,_,avoid⟩ := Head.coverage hold core
  exact ⟨forced_class hold core,size,Finset.disjoint_left.mpr avoid,
    fun _ h => (Head.coverage hold h).1⟩

variable (s : Record q A l b) (e : Corner ↪ Slot E) (f : Rule s.Early)
local notation "o" => Weave.OddCube.origin

def GridFits (C : Corner → W) :=
  ∀ i k, demand (Shore.page A l) (C i) (b.row (e k)) ↔ result s e f i k=true

def hidden (b : Board E) (e : Corner ↪ Slot E) (S : Finset W) := ∀ i, b.row (e i)∉S

theorem faithful {C : Corner → W} (w : Replays s e f S C) (off : hidden b e S) :
    GridFits s e f C := by
  intro i k
  rw [result,decide_eq_true_iff]
  exact (w i).2 _ (off k)

theorem elsewhere (last : e o=s.last)
    (yes : Passes (Select.packet A l) f s.finalCode)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (core : Core (Shore.page A l) T)
    {C : Corner → W} (ok : GridFits s e f C)
    (paid : (C o).length≤(Shore.page A l).length^3) :
    ∃ z∈T, (∀ i, z≠b.row (e i)) ∧ ¬demand (Shore.page A l) (C o) z := by
  have all (k) : demand (Shore.page A l) (C o) (b.row (e k)) := by
    apply (ok _ _).mpr
    rw [reading s e law,last]
    exact Or.inr yes
  by_contra! none
  refine core.whole ⟨_,paid,fun v m => ?_⟩
  by_cases shown : ∃ i, v=b.row (e i)
  · obtain ⟨i,rfl⟩ := shown;exact all i
  exact none _ (Finset.mem_toList.mp m) (not_exists.mp shown)

theorem escape_iff (real : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (last : e o=s.last) (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (twist : SecondExchange.total K15Code.f (result s e f)≠1) :
    (Recover s e f S ↔ Hits (Shore.page A l) (entire (Shore.page A l) S)) ∧
    (∀ r, Recover s e f {r} ↔ r∈forcedSet (Shore.page A l)) := by
  have dom : Shore.page A l∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own A l
  refine ⟨?_,fun r => ?_⟩
  · rw [criterion s e f real big last law,or_iff_right twist]
    exact whole_classes dom
  rw [criterion s e f real big last law,or_iff_right twist,single_hit dom (Shore.no real)]

end
end CoastlineQ.Own.Cube.Plate
#print axioms CoastlineQ.Own.Cube.Plate.whole_classes
#print axioms CoastlineQ.Own.Cube.Plate.names_or_one
#print axioms CoastlineQ.Own.Cube.Plate.elsewhere
#print axioms CoastlineQ.Own.Cube.Plate.escape_iff
