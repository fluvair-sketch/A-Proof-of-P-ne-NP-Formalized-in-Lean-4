import FourthSamples

/-! An adaptive decision tree may request exact complex values at any real point of the given surface. It then names one point. Branching is unbounded and there is no resource restriction between queries. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

namespace Collision
open Apex (Point)
open unitInterval
open scoped ContinuousMap ComplexConjugate
variable {S : Set Point} {r : ℤ} {b s : Bool} {ε δ : ℝ}

inductive Survey (X : Type) : Type
  | guess (p : X)
  | read (p : X) (next : ℂ → Survey X)

namespace Survey
variable {X : Type} {f g : X → ℂ} {q : X} {u : Survey X}
def output (f : X → ℂ) : Survey X → X
  | guess p => p
  | read p k => output f (k (f p))
def queries (f : X → ℂ) : Survey X → ℕ
  | guess _ => 0
  | read p k => queries f (k (f p))+1
def transcript (f : X → ℂ) : Survey X → Finset X
  | guess _ => ∅
  | read p k => insert p (transcript f (k (f p)))

theorem limit (f : X → ℂ) (u : Survey X) : (transcript f u).card ≤ queries f u := by
  induction u with
  | guess _ => simp [transcript,queries]
  | read p k ih =>
    rw [transcript,queries]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))
theorem agree (h : ∀ p∈transcript f u, g p=f p) : output g u = output f u := by
  induction u with
  | guess _ => rfl
  | read p k ih =>
    rw [transcript] at h
    rw [output,output,h p (Finset.mem_insert_self _ _)]
    exact ih _ fun v t => h v (Finset.mem_insert_of_mem t)

def cut (q : X) : ℕ → Survey X → Survey X
  | _,guess p => guess p
  | 0,read _ _ => guess q
  | n+1,read p k => read p (fun a => cut q n (k a))
theorem cutoff (q : X) (f : X → ℂ) (u : Survey X) (n : ℕ) : queries f (cut q n u) ≤ n := by
  induction n generalizing u with
  | zero => cases u <;> simp [cut,queries]
  | succ n ih =>
    cases u with
    | guess p => simp [cut,queries]
    | read p k => rw [cut,queries];exact Nat.succ_le_succ (ih _)
theorem exact_output (q : X) (t : queries f u ≤ n) :
    output f (cut q n u) = output f u := by
  induction n generalizing u with
  | zero => cases u <;> simp_all [cut,output,queries]
  | succ n ih =>
    cases u with
    | guess p => simp [cut,output]
    | read p k =>
      rw [cut,output,output]
      rw [queries] at t
      exact ih (Nat.le_of_succ_le_succ t)

theorem sufficient (P : Finset X) (h : P.Nonempty) :
    ∃ u : Survey X, (∀ f, queries f u+1≤P.card) ∧
      ∀ f : X → ℂ, (∃ p∈P, f p=0) → f (output f u)=0 := by
  induction P using Finset.induction_on with
  | empty => simp at h
  | @insert b P e ih =>
    by_cases w : P.Nonempty
    · obtain ⟨a,k,t⟩ := ih w
      refine ⟨read b (fun v => if v=0 then guess b else a),fun f => ?_,fun f => ?_⟩
      · rw [queries,Finset.card_insert_of_notMem e]
        split
        · rw [queries];have := Finset.card_pos.mpr w;omega
        exact Nat.succ_le_succ (k _)
      rw [output]
      split
      next u => exact fun _ => u
      next u =>
        rintro ⟨p,r,y⟩
        have v : p≠b := fun x => u (x ▸ y)
        exact t f ⟨p,(Finset.mem_insert.mp r).resolve_left v,y⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp w]
    refine ⟨guess b,?_,?_⟩
    · simp [queries]
    simp [output]
end Survey

end Collision

end
end KnotRoundTrip.Next.Fourth
