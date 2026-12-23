import FourthLocations

/-! An explicit candidate set of size 2^n on one fixed positive board. An unbounded-exponent family of point-query lower bounds does not constrain a machine that reads the function description or only has to decide existence. -/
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

def time (j : ℕ) : I := ⟨((j:ℝ)+1)⁻¹,by
  constructor
  · positivity
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])⟩
def position (t : x∈SAT.language) (j : ℕ) : Zone x :=
  ⟨path (time j),(within (not_fixed _) _).mpr t⟩
theorem rational (t : x∈SAT.language) (j : ℕ) :
    inside (position t j).val := not_fixed _
theorem injective (t : x∈SAT.language) : Function.Injective (position t) := by
  intro i j e
  have r : (1:ℝ)/3+(time i).val/6=1/3+(time j).val/6 :=
    congrArg (fun p : Zone x => p.val.1) e
  have h : (time i).val=(time j).val := by linarith
  have k : (i:ℝ)+1=(j:ℝ)+1 := by change ((i:ℝ)+1)⁻¹=((j:ℝ)+1)⁻¹ at h;simpa using h
  exact_mod_cast (add_right_cancel k)
def grid (t : x∈SAT.language) (n : ℕ) :=
  (Finset.range n).image (position t)
theorem size (t : x∈SAT.language) (n : ℕ) : (grid t n).card=n := by
  rw [grid,Finset.card_image_of_injective _ (injective t),Finset.card_range]
theorem internal (t : x∈SAT.language) (n : ℕ) :
    ∀ q∈grid t n, inside q.val := by
  intro p e
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp e
  exact rational _ _
theorem exponential (t : x∈SAT.language) (k : r≠0) (m n : ℕ) :
    good (grid t (2^m)) r n ↔ 2^m≤n+1 := by
  have g : (grid t (2^m)).Nonempty := by
    rw [←Finset.card_pos,size]
    positivity
  rw [exact_queries k _ g (internal _ _) _,size]

theorem same_trace {X : Type} {f a : X → ℂ} (u : Survey X)
    (w : ∀ p∈Survey.transcript a u, f p=a p) :
    Survey.transcript f u=Survey.transcript a u := by
  induction u with
  | guess _ => rfl
  | read p J ih =>
    rw [Survey.transcript] at w
    rw [Survey.transcript,Survey.transcript,w _ (Finset.mem_insert_self _ _)]
    exact congrArg (insert p) (ih _ (fun _ v => w _ (Finset.mem_insert_of_mem v)))

theorem no_finite (t : x∈SAT.language) (k : r≠0) (T : Survey (Zone x)) :
    ∃ f : C(Zone x,ℂ), boundary _ r f ∧ (∃! p, f p=0) ∧
      f (Survey.output f T)≠0 ∧ ∀ p∈Survey.transcript f T, f p≠0 := by
  let a : Zone x → ℂ := standard r
  let S := insert (Survey.output a T) (Survey.transcript a T)
  let n := S.card+1
  have m : S.card<(grid t n).card := by rw [size]; exact Nat.lt_succ_self _
  obtain ⟨f,⟨h,q,g,y⟩,u⟩ := available k _ _ (internal _ _) m
  have e : ∀ p∈Survey.transcript a T, f p=a p :=
    fun p b => u p (Finset.mem_insert_of_mem b)
  have out := Survey.agree e
  have all : ∀ p∈S, f p≠0 := fun p d b => nonvanishing _ k ((u p d).symm.trans b)
  refine ⟨f,h,⟨q,(y q).mpr rfl,fun p s => (y p).mp s⟩,?_,?_⟩
  · rw [out];exact all _ (Finset.mem_insert_self _ _)
  have v := same_trace T e
  rw [v];exact fun p b => all _ (Finset.mem_insert_of_mem b)

end Collision

end
end KnotRoundTrip.Next.Fourth
