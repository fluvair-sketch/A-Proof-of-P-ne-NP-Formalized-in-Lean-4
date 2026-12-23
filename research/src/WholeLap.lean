import WholePrint

/-! All variables are retested at the next cut, including the
measurement apparatus, the two orientations and every introduced
proof bit. Every board at the public cut is literally identical
on arbitrarily many such passes. This assertion is stronger than
equal truth values; it still does not recover the old correlations. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

namespace Expand
variable {φ : CNF}
open TapeCuts (skip)

theorem lift_at (h : clean z) (d : Bool) (i : ℕ) (b : Bool)
    (p : i<N z → observed z i b) :
    ∃ a, CNF.evalTotal a (form d z)=true ∧ a i=b := by
  by_cases k : i<N z
  · let f := Function.update (best z) i b
    have l : legal z f := by
      intro j t
      by_cases m : j=i
      · subst j;rw [show f i=b from Function.update_self _ _ _];exact p k
      rw [show f j=best z j from Function.update_of_ne m _ _]
      exact highest h _ t
    exact ⟨_,low l d,(ite_eq_left k).trans (Function.update_self _ _ _)⟩
  obtain ⟨u,l,r,m⟩ := each d z (i-N z) b
  exact ⟨_,combine (highest h) l (fun _ _ _ _ => rfl),(ite_eq_right k).trans r⟩

theorem one_bit (d : Bool) (z : W) (i : ℕ) (b : Bool) :
    supported (emit d z) i b ↔ clean z ∧ (i<N z → observed z i b) := by
  rw [emit,semantic (shape _ _)]
  constructor
  · rintro ⟨a,l,rfl⟩
    have k := ((iff_solution _ _ _).mp l).1
    exact ⟨possible k,k i⟩
  exact fun p => lift_at p.1 _ _ _ p.2

theorem same_all (d : Bool) (x : W) : same (emit d (compress x)) x := by
  intro i b
  rw [one_bit,viable,scale]
  constructor
  · rintro ⟨h,k⟩
    by_cases t : i<count x
    · exact (entry x i b t).mp (k t)
    exact invisible h i (le_of_not_gt t) b
  intro t
  exact ⟨(Overall.solution x i).mp ⟨_,t⟩,fun h => (entry _ _ _ h).mpr t⟩

theorem fixed_point (d : Bool) (x : W) : compress (emit d (compress x))=compress x :=
  factors (same_all _ _)
theorem round_trip (d : Bool) (x : W) :
    (emit d (compress x)∈ThreeSAT.language ↔ x∈ThreeSAT.language) ∧
    compress (emit d (compress x))=compress x :=
  ⟨(truth _ _).trans (viable x),fixed_point d x⟩

def run (x : W) : List Bool → W
  | [] => x
  | d::t => run (emit d (compress x)) t

theorem replay (x t : W) : compress (run x t)=compress x := by
  induction t generalizing x with
  | nil => rfl
  | cons d t ih => rw [run,ih,fixed_point]

theorem repeated (x t : W) :
    same (run x t) x ∧ (run x t∈ThreeSAT.language ↔ x∈ThreeSAT.language) ∧
    (∀ b, emit b (compress (run x t))=emit b (compress x)) ∧
    (∀ y, compress (hull (compress (run x t)))=compress (run x y)) := by
  exact ⟨(quotient _ _).mp (replay x t),by rw [←verdict,←verdict x,replay],
    fun _ => by rw [replay],fun _ => by rw [hull_same,replay,replay]⟩

theorem lawful (x : W) (d : Bool) :
    (emit d (compress x)∈ThreeSAT.language ↔ asks (compress x)) ∧
    (∀ i b, supported (emit d (compress x)) i b ↔ known (compress x) i b) :=
  ⟨(round_trip d x).1.trans (verdict x).symm,
    fun _ _ => (same_all _ _ _ _).trans (recovers _ _ _).symm⟩
end Expand
end
end KnotRoundTrip.Next.Overall
