import ScreenStack
import ScreenChart

/-! Recover a signed half turn from the actual trajectories.
Use horizontal displacement right-minus-left, and vertical
displacement left-minus-right. This fixes the sign convention. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section
open scoped Real

def xy (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I
@[simp] theorem xy_re (x y : ℝ) : (xy x y).re=x := by simp [xy]
@[simp] theorem xy_im (x y : ℝ) : (xy x y).im=y := by simp [xy]

theorem xy_c {T : Type*} [TopologicalSpace T] {x y : T → ℝ} (a : Continuous x)
    (b : Continuous y) : Continuous (fun t => xy (x t) (y t)) :=
  (Complex.continuous_ofReal.comp a).add ((Complex.continuous_ofReal.comp b).mul continuous_const)

def diff (i : ℕ) (q : Pair) := xy (q.2 2-q.1 2) (q.1 i-q.2 i)
theorem diff_c (i : ℕ) : Continuous (diff i) :=
  xy_c (((continuous_apply _).comp continuous_snd).sub
    ((continuous_apply _).comp continuous_fst))
    (((continuous_apply _).comp continuous_fst).sub ((continuous_apply _).comp continuous_snd))

theorem distinct {i : ℕ} {p : Pair} : diff i p≠0 ↔ seen i p := by
  rw [diff,seen,Ne,Complex.ext_iff,xy_re,xy_im,Complex.zero_re,Complex.zero_im,
    sub_eq_zero,sub_eq_zero,eq_comm (a:=p.2 2)]
  tauto

def angular (e : ℤ) : ℂ := e*((π:ℂ)*Complex.I)
def arc (b : Bool) (t : I) := xy (1-(t:ℝ)-(t:ℝ)) (arch b t-arch (!b) t)
def rotation (b : Bool) : ℂ := if b then -Complex.I else Complex.I

theorem arc_c (b : Bool) : Continuous (arc b) :=
  xy_c ((continuous_const.sub continuous_subtype_val).sub continuous_subtype_val)
    ((arch_c b).sub (arch_c (!b)))

theorem slit (b : Bool) (t : I) : rotation b*arc b t∈Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases s : (t:ℝ)=1/2
  · left;cases b <;> norm_num [rotation,arc,Complex.mul_re,arch,s]
  right
  cases b <;> simp [rotation,arc,Complex.mul_im] <;> intro n <;> apply s <;> linarith

theorem half (b : Bool) : advance (arc b) (angular (B2.step b)) := by
  have m : rotation b≠0 := by cases b <;> simp [rotation,Complex.I_ne_zero]
  have a : arc b 0=1 := by simp [arc,arch,xy]
  have t : arc b 1= -1 := by simp [arc,arch,xy]
  apply (adv_scale m).mpr
  have h := adv_slit (continuous_const.mul (arc_c b)) (slit b)
  have e : Complex.log (rotation b*arc b 1)-Complex.log (rotation b*arc b 0)=
      angular (B2.step b) := by
    rw [a,t]
    cases b <;> simp [rotation,Complex.log_I,Complex.log_neg_I,angular,B2.step] <;> ring
  rw [←e];exact h

theorem sign_change {f : I → ℂ} {d : ℂ} (p : advance f d) :
    advance (fun t => -f t) d := by
  simpa only [neg_one_mul] using (adv_scale (m:= -1) (by simp)).mp p

theorem leg_read (w : W) (s b : Bool) (t : I) :
    diff (spare (Z w)) (leg w s b t)=(if s then -arc b t else arc b t) := by
  have a := (spare_axis w).1
  cases s
  · simp [diff,leg,u,v,original,sheet_switch,sheet_axis a,pathL,pathR,arc]
  apply Complex.ext <;>
    simp [diff,leg,u,v,original,sheet_switch,sheet_axis a,pathL,pathR,arc]

theorem leg_cost (w : W) (s b : Bool) :
    advance (diff (spare (Z w)) ∘ leg w s b) (angular (B2.step b)) := by
  have e : diff (spare (Z w)) ∘ leg w s b =
      fun t => if s then -arc b t else arc b t := funext (leg_read w s b)
  rw [e]
  cases s
  · exact half b
  exact sign_change (half b)

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
