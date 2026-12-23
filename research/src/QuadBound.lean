import QuadTruth
import QuadReverse

/-! A quadratic product on the entire middle board, and an
unconditional P language realizing exactly the same data on these
instances. The quadratic control must not be added to or mistaken for
the fixed-base near-quadratic theorem. -/
namespace KnotRoundTrip.Next.Columns
open Complexity Complexity.SAT BarrierRoundTrip
open KnotRoundTrip.Next.Dense (Vec)
open scoped Classical
noncomputable section

variable {k : ℕ} {M : TM k} {T S : ℕ → ℕ} {L : Language} {s : Bool}

def valid (L : Language) := ∀ n, ∀ u v : Vec n, whole u v∈L ↔ u=v
theorem main (p : valid L) (h : M.DecidesInTimeSpace L T S) (n : ℕ) :
    n*(28*n+2) ≤ Multiple.exponent M (S (N n))*T (N n) :=
  physical (instanceFor L n (p n)) (h:=n) (by simp [Vec]) h

theorem quadratic (p : valid L) (h : M.DecidesInTimeSpace L T S) (n : ℕ) (pos : 0<n) :
    28*(N n)^2 ≤ 96^2*Dense.bill M T S (N n) := by
  have t := Dense.cost (main p h n)
  have q : N n≤96*n := by unfold N;omega
  exact (Nat.mul_le_mul_left 28 (Nat.pow_le_pow_left q 2)).trans (by nlinarith)

theorem genuine (s : Bool) : valid (Spot.problem s) :=
  fun _ u v => (full s u v).2.2.1
theorem control : valid Spot.validZero := fun _ u v => (full false u v).2.1
theorem pair (s : Bool) :
    NPComplete (Spot.problem s) ∧ Spot.validZero∈P ∧
    (∀ n, ∀ u v : Vec n, Elevator.Middle.asks (whole u v) ∧
      (whole u v∈Spot.problem s ↔ whole u v∈Spot.validZero)) ∧
    ∀ (L : Language), L=Spot.problem s ∨ L=Spot.validZero →
      ∀ k (M : TM k) T S, M.DecidesInTimeSpace L T S → ∀ n, 0<n →
        28*(N n)^2 ≤ 96^2*Dense.bill M T S (N n) := by
  refine ⟨Spot.problem_complete _,Spot.knowsZero,fun n u v =>
    ⟨(full s u v).1,(genuine s _ u v).trans (control _ u v).symm⟩,?_⟩
  rintro _ (rfl|rfl) k M T S h
  · exact quadratic (genuine s) h
  exact quadratic control h

end
end KnotRoundTrip.Next.Columns
