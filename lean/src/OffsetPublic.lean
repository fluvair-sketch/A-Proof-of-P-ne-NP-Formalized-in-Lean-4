import OffsetReset
import CalibrateReset

/-! Exact public decision criterion, including invalid/negative
inputs. At the threshold the geometry becomes blind, while the
answer-stage indicator and the two literal bills can still differ. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}
open BarrierRoundTrip
open Spot (flat fiber form plain proj toggle idx)
open Chambers.Geo (draw)
open BarrierRoundTrip.Stars (W)
variable {u : W} {d : Bool} {a : TotalAssignment} {t : ℝ}

open _root_.KnotRoundTrip.Next.Calibration (warm cold tag changed loss)
open Thread (Public Built)
open Plain (price sound)
open Register (Gate exactSecond)
open NameSwap (panel)
variable {g : W → W} {D E : Gate} {w : W}

def broken (d : Bool) (r : Space) (u : W) (y : Space) :=
  y∈cube (Elevator.Middle.expand u) ∧ ¬IsConnected (tube (fiber d u y) r)
def problem (d : Bool) (r : Space) : Language := {u | ∃! y, broken d r u y}
def forbidden (d : Bool) (r : Space) : Language := {u | ¬∃ F, accurate d u r F}

theorem whereAt (d : Bool) (p : ∀ i, 0≤r i) (u : W) (y : Space) :
    broken d r u y ↔ y=0 ∧ Spot.on u ∧ ¬openBoth d r := by
  refine ⟨fun h => (classification d p h.1).2.1.mp h.2,fun v => ?_⟩
  obtain ⟨rfl,k,l⟩ := v
  have t : (0:Space)∈cube (Elevator.Middle.expand u) :=
    Spot.bottom ▸ Chambers.Geo.include_vertex k.2
  exact ⟨t,(classification d p t).2.1.mpr ⟨rfl,k,l⟩⟩

theorem exact_at (d : Bool) (p : ∀ i, 0≤r i) (u : W) :
    u∈problem d r ↔ Spot.on u ∧ ¬openBoth d r := by
  constructor
  · rintro ⟨y,h,_⟩;exact ((whereAt d p u y).mp h).2
  intro t
  exact ⟨0,(whereAt d p u 0).mpr ⟨rfl,t⟩,fun y h => ((whereAt d p u y).mp h).1⟩

theorem whole (d : Bool) (p : ∀ i, 0≤r i) :
    problem d r=forbidden d r ∧
    (openBoth d r → problem d r=∅) ∧
    (¬openBoth d r → problem d r=Spot.problem d ∧ NPComplete (problem d r)) ∧
    (problem d r∈P ↔ openBoth d r ∨ P=NP) := by
  have j : problem d r=forbidden d r := by
    ext u
    change u∈problem d r ↔ ¬∃ F, accurate d u r F
    rw [exact_at d p,(optimal p d u).1];tauto
  have k (e : openBoth d r) : problem d r=∅ := by
    ext u;rw [exact_at d p];simp [e]
  have b (e : ¬openBoth d r) : problem d r=Spot.problem d := by
    ext u;rw [exact_at d p,and_iff_left e]
    exact (Spot.unique d u).symm
  refine ⟨j,k,fun e => ⟨b e,(b e).symm ▸ Spot.problem_complete _⟩,?_⟩
  by_cases t : openBoth d r
  · rw [k t];exact iff_of_true (FPPred.mem_P (FPPred.const False)) (.inl t)
  rw [or_iff_right t,b t]
  exact (Spot.criterion d).2

theorem measured_gate (b : ∀ x, Built x (g x)) (h : Calibration.initial g D)
    (v : Calibration.safe g E) (w : W) (a : ∀ i, 0≤r i) (k : ¬openBoth true r) :
    let z := panel w
    (z∈problem true r ↔ changed D E z ∨ loss g E z) ∧
    (z∈problem true r ↔ ¬∃ F, accurate true z r F) ∧
    (z∈problem true r ↔ Elevator.Screen.minimum (Elevator.Screen.base w)=1) ∧
    (z∈problem true r → ¬changed D E z →
      tag z∈Plain.discarded (cold z) (g (cold z)) (E z) ∧
      3≤price (cold z) (g (cold z)) (E z) ∧ ¬exactSecond (cold z) (g (cold z)) (E z)) := by
  have u : panel w∈problem true r ↔ w∈SAT.language :=
    (exact_at true a _).trans ((and_iff_left k).trans (Spot.panel_on _))
  have t := Calibration.paid b h v w
  have e : panel w∈problem true r ↔ Spot.exceptional true (panel w) 0 :=
    (exact_at _ a _).trans ((and_iff_left k).trans
      ((Spot.identified _ _ _).trans (and_iff_right rfl)).symm)
  refine ⟨e.trans t.2.1.symm,?_,?_,fun p n => Calibration.no_update b h v (u.mp p) n⟩
  · exact Set.ext_iff.mp (whole true a).1 _
  rw [u,Elevator.Screen.exact_price,←Elevator.Screen.holds]
  by_cases f : (Elevator.Screen.base w).Satisfiable <;> simp [f]

/-- Both readings can have perfectly reliable FP gates on an
unbounded family with no continuous extension below the threshold. -/
theorem public_family (b : ∀ x, Built x (g x)) :
    ∃ D E, Public D ∧ Public E ∧ ∀ w,
      let z := Spot.Free.board w
      (sound (warm z) (g (warm z)) (D z) ∧ price (warm z) (g (warm z)) (D z)=1) ∧
      (sound (cold z) (g (cold z)) (E z) ∧ price (cold z) (g (cold z)) (E z)=1) ∧
      exactSecond (cold z) (g (cold z)) (E z) ∧ changed D E z ∧
      ∀ r : Space, (∀ i, 0≤r i) → (z∈problem true r ↔ ¬openBoth true r) := by
  refine ⟨Calibration.old,Spot.choose Spot.Free.name,Calibration.known,
    Spot.public_choice Spot.Free.names.1,fun w => ?_⟩
  let z := Spot.Free.board w
  have a := Calibration.always b (Spot.Free.code w)
  have u := Spot.optimal b (Spot.Free.peak w)
  have p : Spot.Free.code w∈SAT.language := (Spot.panel_on _).mp (Spot.Free.yes _)
  have n : tag z≠Spot.Free.name z := fun e =>
    (Calibration.first_truth _).mp (e.symm ▸ Spot.Free.peak w) p
  refine ⟨⟨a.1,a.2.1⟩,⟨u.1,u.2.1⟩,u.2.2,?_,fun r h =>
    (exact_at true h _).trans (and_iff_right (Spot.Free.yes _))⟩
  change decide (tag z=tag z)≠decide (tag z=Spot.Free.name z)
  rw [decide_eq_true rfl,decide_eq_false n];decide
end
end KnotRoundTrip.Next.Offset
