import FourthOptimum

/-! Unit clearance distinguishes the two cases by a gap of two. A public score is only required to admit a uniform polynomial comparison with 1. No model of exact real arithmetic is assumed. -/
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

def optimumAt (z : W) (r : ℤ) (t : ℝ) :=
  fits (surface z true) r 1 t ∧ ∀ u, fits (surface z true) r 1 u → t≤u
def exactValue (x : W) : ℝ := if x∈SAT.language then 2 else 0
theorem best (k : r≠0) (x : W) : optimumAt (middle x) r (exactValue x) :=
  ⟨(sharp x k).mpr le_rfl,fun _ => (sharp x k).mp⟩
theorem unique (k : r≠0) (x : W) (v : ℝ) :
    optimumAt (middle x) r v ↔ v=exactValue x := by
  constructor
  · intro t
    exact le_antisymm (t.2 _ (best k x).1) ((best k x).2 _ t.1)
  rintro rfl;exact best k x

def readable (g : W → ℝ) := {z | 1<g z}∈P
def close (g : W → ℝ) := ∀ x, |g (middle x)-exactValue x|<1
theorem half (g : W → ℝ) (t : close g) (x : W) :
    x∈SAT.language ↔ 1<g (middle x) := by
  have a := (abs_lt.mp (t x))
  unfold exactValue at a
  by_cases y : x∈SAT.language
  · rw [ite_eq_left y] at a
    exact iff_of_true y (by linarith)
  rw [ite_eq_right y] at a
  exact iff_of_false y (by linarith)

theorem threshold :
    (∃ g, readable g ∧ close g) ↔ P=NP := by
  constructor
  · rintro ⟨g,h,v⟩
    have p : SAT.language ≤ₚ {z | 1<g z} := ⟨_,first_fp,half g v⟩
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (p.mem_P h)
  intro e
  let g := fun z => if z∈language then (2:ℝ) else 0
  have h : {z | 1<g z}=language := by
    ext z
    by_cases w : z∈language <;> simp [g,w] <;> norm_num
  refine ⟨g,?_,fun x => ?_⟩
  · rw [readable,h];exact hard_slot.mem_P_iff_P_eq_NP.mpr e
  by_cases v : x∈SAT.language <;> simp [g,answer,exactValue,v]

theorem equality_case :
    readable (fun _ => 1) ∧ ∀ x, |1-exactValue x|=1 := by
  refine ⟨(FPPred.const ((1:ℝ)<1)).mem_P,?_⟩
  intro x
  unfold exactValue
  split <;> norm_num

theorem precise_obligation :
    PNP.ArithmeticTransfer.SourceTransfer ↔
      ∀ g : W → ℝ, readable g → ∃ x, ∀ (r : ℤ), r≠0 → ∀ v,
        optimumAt (middle x) r v → 1≤|g (middle x)-v| := by
  rw [BarrierRoundTrip.Positive.Lap.r1_strength,Ne,←threshold]
  constructor
  · intro y g h
    have e : ¬close g := fun p => y ⟨g,h,p⟩
    unfold close at e
    push Not at e
    obtain ⟨x,f⟩ := e
    exact ⟨x,fun _ t v m => by rw [(unique t x v).mp m];exact f⟩
  rintro h ⟨g,t,u⟩
  obtain ⟨x,f⟩ := h g t
  exact not_lt_of_ge (f 2 (by decide) _ (best (by decide : (2:ℤ)≠0) x)) (u x)

end Collision

end
end KnotRoundTrip.Next.Fourth
