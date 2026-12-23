import TurnTrace

/-! Uniform approximation to the exact schedule, with no restriction
on the values, is more demanding than preservation of a winding number.
Here the loss of resolution at error 1 is sharp in a family. -/
namespace KnotRoundTrip.Next.Turns
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span SAT3)
open Spot.Ordered (code)
open B2 (Diagram)
open Expo (widthSet)
open unitInterval
open scoped Classical
noncomputable section
variable {w x v : W} {n : ℕ} {p : W → Bool}

variable {g : I → ℂ} {V r : ℝ}
theorem close_speed (h : 8≤w.length) (c : close (projected w n p) g r) (s : speed g V) :
    4*(1-r)*2^n≤V := by
  let a := List.replicate n false
  have size : a.length=n := List.length_replicate
  let u := locate a 0
  let v := locate a mid
  have b : (2:ℝ)^n*((v:ℝ)-(u:ℝ))=1/2 := by
    rw [←size];exact length _ _
  have pos : 0<(2:ℝ)^n := by positivity
  have ord : u≤v := by
    change (u:ℝ)≤(v:ℝ)
    by_contra! z
    have a := mul_neg_of_pos_of_neg pos (sub_neg.mpr z)
    linarith
  have e := stops h a p
  rw [size] at e
  have small : 2-2*r≤‖g v-g u‖ := by
    have q : dist (projected w n p v) (projected w n p u)=2 := by
      unfold v u
      rw [e.1,e.2,dist_eq_norm,show (-1:ℂ)-1= -2 by ring]
      norm_num
    have lo := c u
    have hi := c v
    have z := dist_triangle (projected w n p v) (g v) (projected w n p u)
    have d := dist_triangle (g v) (g u) (projected w n p u)
    rw [dist_comm (g u) _] at d
    rw [←dist_eq_norm]
    linarith
  have A := mul_le_mul_of_nonneg_left (small.trans (s u v ord)) pos.le
  rw [mul_left_comm _ V,b] at A
  linarith

theorem coarse (h : 8≤w.length) (n : ℕ) (p : W → Bool) :
    close (projected w n p) (fun _ => 0) 1 ∧ speed (fun _ => 0) 0 := by
  exact ⟨fun t => by simpa only [dist_zero_right] using (actual h n p t).2,
    fun _ _ _ => by simp⟩

theorem preserved {k : ℕ} (h : 8≤w.length)
    (a : Spot.Ordered.Screen.advance g (Spot.Ordered.Screen.angular (2*(k:ℤ))))
    (x : W) (t : x∈SAT3) (b : k=Tickets.rank x)
    (s : speed g V) (d : gap g r) (p : 0≤r) :
    4*r*(2:ℝ)^(x.length+3)≤V ∧
    (∀ t, 1/2≤‖projected w (span x) (live x) t‖) := by
  have l : (2:ℝ)^(x.length+3)≤(k:ℝ) := by rw [b];exact_mod_cast (Tickets.magnitude x).mpr t
  exact ⟨(mul_le_mul_of_nonneg_left l (by positivity : 0≤4*r)).trans (speed_bound a s d),
    fun t => (actual h _ _ t).1⟩

theorem tracing (h : 8≤w.length) (x : W)
    (u : close (projected w (span x) (live x)) g r) (s : speed g V) :
    4*(1-r)*2^span x≤V := close_speed h u s

end
end KnotRoundTrip.Next.Turns
