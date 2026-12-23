import FenceArea

/-! The Euler difference on the same inputs exceeds every fixed
polynomial in the real run costs of any given polynomial-time decider.
The decision still requires a quadratic dynamic space-time payment.
Both bounds concern the SAME stopped execution. -/
namespace KnotRoundTrip.Next.Fence
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.ClockBridge PNP.TriangleSimulation
open Finset
open scoped Classical
noncomputable section

open Elevator.Horizontal (stopped)
open Elevator.History (Correct)
open Polynomial (X)
variable {n t m : ℕ} {M : TM n} {x : W} {T : ℕ → ℕ}

def excess (z : W) := (chi (source z)-1).natAbs
def bill (M : TM n) (x : W) (t : ℕ) := x.length+t+areaAt M x t+1

theorem jump (h : 0<m) (u : Row m) : 2^m≤excess (panel u u)+1 := by
  have p := (contour h u u).2.1 rfl
  have q := loss m (fun _ => false)
  rw [same_chi (show same m (fun _ => false) (fun _ => false) from fun _ _ => rfl)] at q
  rw [excess,p];exact q

theorem ceiling (q : Polynomial ℕ) (d : ℕ) :
    ∃ K, ∀ m≥K, ∀ u : Row m, ∀ t, stopped M (panel u u) t →
      t≤q.eval (N m) → (bill M (panel u u) t)^d < excess (panel u u) := by
  let l : Polynomial ℕ := 126*X+54
  let v := q.comp l
  let g := (l+v+v*(v+1)+1)^d+1
  obtain ⟨k,r⟩ := Turns.poly g
  refine ⟨k+1,fun m a u t h f => ?_⟩
  have p := r m (by omega)
  have e : l.eval m=N m := by simp [l,N]
  have j : v.eval m=q.eval (N m) := by unfold v; rw [Polynomial.eval_comp,e]
  have upper : bill M (panel u u) t≤l.eval m+v.eval m+v.eval m*(v.eval m+1)+1 := by
    have f0 : t≤v.eval m := j.symm ▸ f
    have w := (minimal h).2.2.trans (Nat.mul_le_mul f0 (Nat.add_le_add_right f0 1))
    rw [bill,size,e];omega
  have l1 := Nat.pow_le_pow_left upper d
  simp only [g,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one] at p
  have u1 := jump (by omega : 0<m) u
  omega

theorem polynomial {d : ℕ} (q : BigO T (·^d)) (p : M.DecidesInTime problem T) (b : ℕ) :
    ∃ K, ∀ m≥K, ∀ u : Row m, ∀ t, stopped M (panel u u) t →
      (bill M (panel u u) t)^b < excess (panel u u) := by
  obtain ⟨f,l⟩ := q.pow_polynomial_bound
  obtain ⟨k,r⟩ := ceiling (M:=M) f b
  refine ⟨k,fun m a u t h => r _ a _ _ h ?_⟩
  obtain ⟨c,v,j,y,d,_⟩ := p (panel u u)
  obtain ⟨e,s,g⟩ := h
  rw [Elevator.Horizontal.unique_time s y g d]
  exact j.trans (by rw [size];exact l _)

theorem joint :
    problem∈P ∧
    ∃ a : ∀ m, Row m,
     (∀ n (M : TM n), ∃ K, ∀ m≥K, solves M m → required M (a m)) ∧
     ∀ n (M : TM n) (T : ℕ → ℕ) (d : ℕ), BigO T (·^d) → M.DecidesInTime problem T →
       ∀ b : ℕ, ∃ K, ∀ m≥K,
        let z := panel (a m) (a m)
        z∈problem ∧ (∀ y, critical z y ↔ y=0) ∧
        required M (a m) ∧
        (∃ t, stopped M z t) ∧
        (∀ t, stopped M z t →
          14*m^2<(Multiple.constant M+1)*areaAt M z t ∧
          (bill M z t)^b < excess z) := by
  obtain ⟨a,h⟩ := demanding
  refine ⟨fast,a,h,fun n M T d p g b => ?_⟩
  obtain ⟨k,r⟩ := h n M
  obtain ⟨l,t⟩ := polynomial p g b
  refine ⟨k+l+1,fun m v => ?_⟩
  have pos : 0<m := by omega
  have q := r m (by omega) (from_run g pos)
  let z := panel (a m) (a m)
  obtain ⟨c,j,_,s,u,_⟩ := g z
  exact ⟨(verdict pos _ _).mpr rfl,fun y => (localizes _ y).trans
    (and_iff_right ((verdict pos _ _).mpr rfl)),q,⟨j,_,s,u⟩,fun i f =>
    ⟨(q i f).1,t _ (by omega) _ _ f⟩⟩

end
end KnotRoundTrip.Next.Fence
