import TurnLimit

/-! A geometric speed bound, independent of the length of a chosen
diagram. Split a lifted angle at multiples of π using the IVT.
No differentiability and no monotonicity of the lift are required. -/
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

open scoped Real
open Spot.Ordered.Screen (advance angular)

def speed (f : I → ℂ) (V : ℝ) :=
  ∀ s t : I, s≤t → ‖f t-f s‖≤V*((t:ℝ)-(s:ℝ))
def gap (f : I → ℂ) (r : ℝ) := ∀ t, r≤‖f t‖

theorem antipodes {a b : ℂ} (h : b.im-a.im=π) :
    ‖Complex.exp b-Complex.exp a‖=‖Complex.exp b‖+‖Complex.exp a‖ := by
  let c := Real.exp (b.re-a.re)
  have p : 0<c := Real.exp_pos _
  have e : b=(((b.re-a.re:ℝ):ℂ)+(π:ℂ)*Complex.I)+a := by
    apply Complex.ext <;> simp
    linarith
  have v : Complex.exp b= -(c:ℂ)*Complex.exp a := by
    conv_lhs => rw [e,Complex.exp_add,Complex.exp_add,Complex.exp_pi_mul_I,
      ←Complex.ofReal_exp,mul_neg_one]
  have g : -(c:ℂ)*Complex.exp a-Complex.exp a= -((c+1:ℝ):ℂ)*Complex.exp a := by
    push_cast;ring
  rw [v,g,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),
    norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  ring

theorem crossings {f u : I → ℂ} {V r : ℝ} (c : Continuous u)
    (l : ∀ t, Complex.exp (u t)=f t) (s : speed f V) (g : gap f r)
    {a b : I} (h : a≤b) (n : ℕ) (v : (u b).im-(u a).im=n*π) :
    2*r*n≤V*((b:ℝ)-(a:ℝ)) := by
  induction n generalizing b with
  | zero =>
    rw [Nat.cast_zero,mul_zero]
    exact (norm_nonneg _).trans (s a b h)
  | succ n ih =>
    rw [Nat.cast_succ] at v
    have t := Real.pi_pos
    have m : (u a).im+(n:ℝ)*π∈Set.Icc (u a).im (u b).im := by
      constructor
      · exact le_add_of_nonneg_right (by positivity)
      linarith
    obtain ⟨y,⟨ay,yb⟩,j⟩ := intermediate_value_Icc h
      (Complex.continuous_im.comp c).continuousOn m
    change (u y).im=_ at j
    have prev := ih ay (by linarith)
    have now := s y b yb
    have d := antipodes (a:=u y) (b:=u b) (by linarith)
    rw [l,l] at d
    rw [d] at now
    rw [Nat.cast_succ]
    linarith [g b,g y]

theorem speed_bound {f : I → ℂ} {V r : ℝ} (a : advance f (angular (2*(n:ℤ))))
    (s : speed f V) (g : gap f r) : 4*r*n≤V := by
  obtain ⟨u,c,l,v⟩ := a
  have d : (u 1).im-(u 0).im=((2*n:ℕ):ℝ)*π := by
    rw [←Complex.sub_im,v,angular];simp
  have y := crossings c l s g zero_le_one (2*n) d
  norm_num at y
  linarith

end
end KnotRoundTrip.Next.Turns
