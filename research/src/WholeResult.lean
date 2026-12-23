import WholeLap
import WholeMarker
import SquareWarm

/-! Complete public interface. Compression is an operation on
one full 3-CNF word. A caller has no extra key, old prefix, original
length, task suffix or physical selector at the second boundary. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

open Expand (emit run)
theorem complete :
    NPComplete ThreeSAT.language ∧ Elevator.Middle.language∈P ∧
    (compress∈FP ↔ P=NP) ∧ (∀ x y, compress x=compress y ↔ same x y) ∧
    (∀ x, asks (compress x) ↔ x∈ThreeSAT.language) ∧
    (∀ d, emit d∈FP ∧ ∀ z, (Expand.form d z).Is3CNF) ∧
    (∀ x t, compress (run x t)=compress x ∧ same (run x t) x ∧
      (run x t∈ThreeSAT.language ↔ x∈ThreeSAT.language) ∧
      (∀ d, emit d (compress (run x t))=emit d (compress x))) ∧
    (∀ x i b, supported x i b ↔ known (compress x) i b) ∧
    (∀ w, source w∈ThreeSAT.language ∧ compress (source w)=fixed w ∧
      (Spot.on (compress (source w)) ↔ w∈SAT.language)) ∧
    NPComplete Sensor.event ∧ Sensor.testing∈P := by
  refine ⟨ThreeSAT.NPComplete_language,Elevator.Middle.in_P,cost,quotient,verdict,
    fun d => ⟨Expand.fast _,Expand.shape d⟩,fun x t => ?_,fun x i b => (recovers _ _ _).symm,
    fun w => ⟨yes w,hit w,by rw [hit,clear]⟩,Sensor.complete,Sensor.visible⟩
  obtain ⟨a,b,c,_⟩ := Expand.repeated x t
  exact ⟨Expand.replay _ _,a,b,c⟩
end
end KnotRoundTrip.Next.Overall
