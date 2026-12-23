import SlotTest

/-! A fixed scale, using the actual parabolic endpoints. The
Euclidean distance from the lower midpoint to every point of
the upper arc is at least one. The real axis is simultaneously
within one half of both the identity and the fold on the oval. -/
namespace KnotRoundTrip.Next.SlotSpace
open Complexity BarrierRoundTrip Finset
open Elevator.Middle (W)
open unitInterval
open scoped Classical
noncomputable section
open Spot.Ordered.Screen (arc xy)
open Register (Gate)
open Reverse (firstSet)
open Thread (best)

def axis (z : ℂ) := xy z.re 0
theorem cont : Continuous axis := Spot.Ordered.Screen.xy_c Complex.continuous_re continuous_const

theorem real_part : focus.re=0 := by norm_num [focus,arc]
theorem lower_bound {z : ℂ} (h : z∈upper) : 1≤dist z focus := by
  obtain ⟨t,rfl⟩ := h
  have formula :
      dist (arc true t) focus ^2 = 1+((1-2*(t:ℝ))^2/2)^2 := by
    rw [dist_eq_norm,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,real_part,test_point.2,arc,
      Spot.Ordered.Screen.xy_re,Spot.Ordered.Screen.xy_im,Spot.Ordered.arch,
      Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
    ring
  nlinarith [sq_nonneg ((1-2*(t:ℝ))^2/2),dist_nonneg (x:=arc true t) (y:=focus)]

theorem vertical {p q : ℂ} (e : p.re=q.re) : dist p q=|p.im-q.im| := by
  rw [←sq_eq_sq₀ dist_nonneg (abs_nonneg _),dist_eq_norm,
    ←Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq_abs]
  simp [e,pow_two]

theorem axis_focus : dist (axis focus) focus=1/2 := by
  rw [vertical (by simp [axis])]
  norm_num [axis,test_point.2]

theorem on_oval {p : ℂ} (t : p∈oval) : |p.im|≤1/2 := by
  have h (x : I) : |(2:ℝ)*x*(1-(x:ℝ))|≤1/2 := by
    have sq := sq_nonneg ((x:ℝ)-1/2)
    have m := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) x.property.1)
      (sub_nonneg.mpr x.property.2)
    rw [abs_of_nonneg m];nlinarith
  rcases t with ⟨x,rfl⟩|⟨x,rfl⟩ <;> simpa [arc,Spot.Ordered.arch] using h x

theorem common_approx {p : ℂ} (t : p∈oval) (b : Bool) :
    dist (axis p) (map b p)≤1/2 := by
  have e : (axis p).re=(map b p).re := by cases b <;> simp [axis,map,fold]
  rw [vertical e]
  cases b <;> simpa [axis,map,fold] using on_oval t

variable {C : W → W} {D : Gate} {R : Reader}

theorem distance (c : ∀ x, Positive.compiled x (C x)) (p : realizer C D R)
    {x a : W} (q : a∈firstSet D x) :
    (best x a → 1≤dist (R x a focus) focus) ∧ (¬best x a → R x a focus=focus) := by
  refine ⟨?_,(gap c p q).2⟩
  intro t
  have u := p x a q
  obtain ⟨l,r⟩ := available (c x) D a q
  have e : a∉Reverse.lastSet D x :=
    fun v => ((Reverse.active _ _ _).mp (Reverse.last_mem.mp v)).2 t
  rw [l,r,ite_eq_right e] at u
  exact lower_bound (u.2.2.1 test_point.1)

theorem barrier {m : ℝ} {x a : W} {z : ℂ}
    (c : ∀ x, Positive.compiled x (C x)) (p : realizer C D R) (q : a∈firstSet D x)
    (h : dist z (R x a focus)≤m) (t : m<1/2) :
    dist z focus<1/2 ↔ ¬best x a := by
  obtain ⟨j,k⟩ := distance c p q
  constructor
  · intro v r
    have e := dist_triangle (R x a focus) z focus
    rw [dist_comm (R x a focus) z] at e
    linarith [j r]
  intro v;rw [k v] at h;exact h.trans_lt t

end
end KnotRoundTrip.Next.SlotSpace
