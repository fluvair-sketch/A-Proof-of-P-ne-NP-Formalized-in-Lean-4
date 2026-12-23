import LatchSurvey
import WitnessScreenResult

/-! Same public P input, same threshold, same explicit witness.
A motor that updates its interpretation is not obliged to keep
the old response. The discrepancy precedes the measurement and
is also the semantic price of the two physical elevator tests. -/
namespace KnotRoundTrip.Next.Calibration
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best Built Public ports)
open Plain (price sound discarded)
open Register (Gate exactSecond)
open NameSwap (panel)
open Spot (on)
open scoped Classical
noncomputable section
variable {w z x y a : W} {D E : Gate} {g : W → W}

def warm (z : W) := Spot.text z
def cold (z : W) := Spot.emit true z
def tag (z : W) := Guard.start (warm z)
def meter (b : Bool) (z : W) := Elevator.Screen.printed b (Spot.data z)
def settled (z : W) := meter true z∈Elevator.Circuit.closed

theorem tag_fp : tag∈FP := mem_FP_comp Spot.simple_fp Guard.start_fp
theorem meter_fp (b : Bool) : meter b∈FP :=
  mem_FP_comp (Elevator.Middle.col_fp false) (Elevator.Screen.uniform b)
theorem read (b : Bool) (w : W) : meter b (panel w)=Elevator.Screen.printed b w := by
  rw [meter,Spot.data,NameSwap.entire]
theorem unchanged (z : W) : (cold z).length=(warm z).length ∧ tag z=Guard.start (cold z) := by
  have h : (cold z).length=(warm z).length := Spot.unchanged true z
  exact ⟨h,by rw [tag,Guard.start,Guard.start,Shores.span,Shores.span,h]⟩

theorem upper (w : W) : best (warm (panel w)) (tag (panel w)) :=
  (Spot.Ten.fits (w:=w) (x:=Spot.text (panel w)) (.inr rfl)).1
theorem present (w : W) :
    ThreeSAT.Witness (warm (panel w)) [] ∧ ThreeSAT.Witness (cold (panel w)) [] ∧
    candidate (warm (panel w)) (tag (panel w)) ∧ candidate (cold (panel w)) (tag (panel w)) ∧
    Shores.payload (tag (panel w))=[] := by
  have a := (Spot.positive true w).2
  refine ⟨(Spot.same_answer true _ []).mpr a,a,(upper _).1,?_,Shape.decoded _ _⟩
  rw [(unchanged _).2];exact Shape.accepted a

theorem first_truth (w : W) : best (cold (panel w)) (tag (panel w)) ↔ w∉SAT.language := by
  have g : Guard.first (cold (panel w)) ↔ w∈SAT.language :=
    (Spot.guard_first _).trans (Spot.panel_on w)
  rw [←g,(unchanged _).2]
  constructor
  · rintro h ⟨v,p,b⟩
    exact not_lt_of_ge (h.2 _ (Shape.accepted p)) (Guard.higher p b)
  intro t
  exact ⟨Shape.accepted (Spot.positive _ w).2,fun _ p => Guard.lower t p⟩

theorem switch (w : W) :
    let z := panel w
    (best (cold z) (tag z) ↔ settled z) ∧
    (¬settled z ↔ Spot.exceptional true z 0) ∧
    (¬settled z ↔ ∃! y, Spot.exceptional true z y) ∧
    (¬settled z ↔ Elevator.Screen.minimum (Elevator.Screen.base (Spot.data z))=1) ∧
    (¬settled z ↔ ∀ a : W, a.length=2 → Elevator.Circuit.twoSides (meter true z) a) ∧
    (∀ a, best (cold z) a → ((¬∃ v, Spot.k15 (Shores.payload a) v) ↔ ¬settled z)) ∧
    (¬settled z → ¬∃ f, Spot.extendsCode true z f) := by
  let z := panel w
  have e : ¬settled z ↔ w∈SAT.language := by
    rw [settled,show z=panel w from rfl,read]
    exact (Elevator.Screen.observation w).2.2.2.2
  have k : ¬settled z ↔ Spot.exceptional true z 0 :=
    e.trans (((Spot.identified true z 0).trans ((and_iff_right rfl).trans
      (Spot.panel_on w))).symm)
  refine ⟨(first_truth _).trans (by rw [←e,not_not]),k,e.trans (Spot.active _ _).symm,?_,
    ?_,fun a h => ((Spot.seen (NameSwap.panel_yes w) h).trans k.symm),
    fun u => Spot.no_extension _ ((Spot.panel_on w).mpr (e.mp u))⟩
  · change ¬settled z ↔ _
    rw [e,Spot.data,NameSwap.entire,Elevator.Screen.exact_price,←Elevator.Screen.holds]
    by_cases h : (Elevator.Screen.base w).Satisfiable <;> simp [h]
  have h (a : W) (l : a.length=2) : Elevator.Circuit.twoSides (meter true z) a ↔ w∈SAT.language := by
    rw [show z=panel w from rfl,read]
    exact (Elevator.Screen.table true (Elevator.Screen.base w) l).2.1.trans
      ((and_iff_right rfl).trans (Elevator.Screen.holds _))
  exact e.trans ⟨fun t a l => (h a l).mpr t,fun t => (h [false,false] rfl).mp (t _ rfl)⟩

theorem common (w : W) :
    let z := panel w
    (∀ b, Elevator.Middle.compress (pair (Elevator.Middle.originalBoard b) (NameSwap.jobsFor w))=z) ∧
    (∀ f : W → W, ¬∀ b, ThreeSAT.Witness (Elevator.Middle.oldForm b).encode
       (f (Elevator.Middle.compress (pair (Elevator.Middle.originalBoard b) (NameSwap.jobsFor w))))) ∧
    Elevator.Middle.asks z ∧
    (∀ u, ThreeSAT.Witness (warm z) (Spot.turn true u) ↔ ThreeSAT.Witness (cold z) u) ∧
    (∀ u, Spot.forget z (Spot.turn true u)=Spot.forget z u) ∧
    Elevator.Screen.reports (meter false z) (meter true z) ∧
    (∀ b, meter b z∈Elevator.Wall.control) ∧
    meter false z∈Elevator.Circuit.closed ∧
    (settled z ↔ w∉SAT.language) := by
  simp only [read]
  have u := Elevator.Screen.observation w
  exact ⟨NameSwap.raw _,Elevator.Middle.cannot_restore _,NameSwap.panel_yes _,
    Spot.same_answer true _,fun r => (Spot.same_projection_word true _ r).1,
    Elevator.Screen.twins _,fun b => (u.2.2.1 b).2,u.2.2.2.1,by
      rw [settled,read,←u.2.2.2.2,not_not]⟩
end
end KnotRoundTrip.Next.Calibration
