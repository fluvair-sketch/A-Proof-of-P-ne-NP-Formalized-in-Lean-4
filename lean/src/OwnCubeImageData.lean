import FWKernelTwist
import OwnPortBoard

/-! The eight checks are fixed once. Each outer address, row and inner
    address may use its own circuit. The cubic price is per circuit. -/
namespace CoastlineQ.Own.Cube.Image
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next
open BarrierRoundTrip
open Weave.OddCube (Corner)
open ProjectedDensity (Witness)
open FinalWeave.Kernel (Panel)
open scoped Classical
noncomputable section

variable {E m n : ℕ} (b : Port.Board E) (e : Corner ↪ PNP.Replay.Slot E)

def Can := ∀ g : Corner → Bool, ∃ C : RawCircuit,
  C.WellFormed (Coast.Native.width (2*b.page.length+3)) ∧ C.encode.length≤b.page.length^3 ∧
    ∀ j, Feedback.Native.demand b.page C.encode (b.row (e j)) ↔ g j=true

def Realized (T : Stack.Tables m n) :=
  ∀ (a : Witness m) (i : Corner) (v : Witness n), ∃ C : RawCircuit,
    C.WellFormed (Coast.Native.width (2*b.page.length+3)) ∧ C.encode.length≤b.page.length^3 ∧
      ∀ j, Feedback.Native.demand b.page C.encode (b.row (e j)) ↔ T a i j v=true

theorem realize (can : Can b e) (T : Stack.Tables m n) : Realized b e T :=
  fun a i v => can (fun j => T a i j v)

/-- A single family of codes can witness all the individual choices for a given table. -/
theorem codes {T : Stack.Tables m n} (h : Realized b e T) :
    ∃ C : Witness m → Corner → Witness n → RawCircuit, ∀ a i v,
      (C a i v).WellFormed (Coast.Native.width (2*b.page.length+3)) ∧
      (C a i v).encode.length≤b.page.length^3 ∧
      ∀ j, Feedback.Native.demand b.page (C a i v).encode (b.row (e j)) ↔ T a i j v=true := by
  exact ⟨fun a i v => (h a i v).choose,fun a i v => (h a i v).choose_spec⟩

def zeroAddress : Witness 0 := fun _ => false

theorem address_eq (v : Witness 0) : v=zeroAddress :=
  funext fun i => Fin.elim0 i

def block (T : Stack.Tables 0 0) : Panel := fun i j => T zeroAddress i j zeroAddress

theorem project_zero (T : Stack.Tables 0 0) (a : Witness 0) :
    ProjectedDensity.project (T a) = block T := by
  rw [address_eq a]
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [ProjectedDensity.project,decide_eq_true_iff]
  refine ⟨?_,fun h => ⟨zeroAddress,h⟩⟩
  rintro ⟨v,h⟩
  rw [address_eq v] at h
  exact h

theorem zero_iff (T : Stack.Tables 0 0) :
    Stack.accepts K15Code.f T ↔ SecondExchange.total K15Code.f (block T)=1 := by
  rw [←ThreeBarriers.same_fold]
  constructor
  · rintro ⟨a,h⟩
    rwa [project_zero] at h
  exact fun h => ⟨zeroAddress,by rwa [project_zero]⟩

def Paid (C : Corner → RawCircuit) :=
  ∀ i, (C i).WellFormed (Coast.Native.width (2*b.page.length+3)) ∧
    (C i).encode.length≤b.page.length^3

def panel (C : Corner → RawCircuit) : Panel := fun i j =>
  decide (Feedback.Native.demand b.page (C i).encode (b.row (e j)))

theorem zero_codes {T : Stack.Tables 0 0} (h : Realized b e T) :
    ∃ C : Corner → RawCircuit, Paid b C ∧ block T=panel b e C ∧
      (Stack.accepts K15Code.f T ↔ SecondExchange.total K15Code.f (panel b e C)=1) := by
  obtain ⟨D,ok⟩ := codes b e h
  let C := fun i => D zeroAddress i zeroAddress
  have eq : block T = panel b e C := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    rw [panel,decide_eq_true_iff]
    exact ((ok zeroAddress i zeroAddress).2.2 j).symm
  refine ⟨C,fun i => ⟨(ok _ i _).1,(ok _ i _).2.1⟩,eq,?_⟩
  rw [zero_iff,eq]

theorem every_panel (can : Can b e) (G : Panel) :
    ∃ C : Corner → RawCircuit, Paid b C ∧ G=panel b e C := by
  obtain ⟨C,paid,eq,_⟩ := zero_codes b e
    (realize b e can (show Stack.Tables 0 0 from fun _ i j _ => G i j))
  exact ⟨C,paid,eq⟩

end
end CoastlineQ.Own.Cube.Image
#print axioms CoastlineQ.Own.Cube.Image.realize
#print axioms CoastlineQ.Own.Cube.Image.zero_iff
#print axioms CoastlineQ.Own.Cube.Image.zero_codes
#print axioms CoastlineQ.Own.Cube.Image.every_panel
