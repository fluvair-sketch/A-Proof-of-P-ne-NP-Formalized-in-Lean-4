import SquareMoves
import SquareGap

/-! Measure relative displacement in the canonical ordered XY
plane with an orientation-preserving rotation and a positive
rescaling. On these two real paths it agrees exactly with the
first point's vector from the center. No arithmetic sign is used. -/
namespace KnotRoundTrip.Next.Square
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space corner cube unit draw)
open Spot (flat proj)
open Flags (co corner_of)
open NameSwap (panel)
open Thread (candidate best Built Public)
open Plain (price sound discarded)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {u v w z x y : W} {a b : TotalAssignment} {p q r : Space} {d : Bool} {i j : ℕ}
open Spot.Ordered.Screen (advance adv_slit adv_unique adv_scale adv_fixed angular rotation xy xy_c slide)
variable {f g s : Bool}

def ray (p : Space) := xy (1-p 2-p 1) (p 2-p 1)
def separation (p : Pair) :=
  xy (((p.2 2-p.1 2)+(p.2 1-p.1 1))/2) (((p.1 2-p.2 2)-(p.1 1-p.2 1))/2)
def walk (f : Bool) (t : I) := xy (1-read f t-read (!f) t) (read f t-read (!f) t)
theorem ray_c : Continuous ray :=
  xy_c ((continuous_const.sub (continuous_apply 2)).sub (continuous_apply 1))
    ((continuous_apply 2).sub (continuous_apply 1))
theorem walk_c (f : Bool) : Continuous (walk f) :=
  xy_c ((continuous_const.sub (c_read f)).sub (c_read (!f))) ((c_read f).sub (c_read (!f)))
theorem relation (z : W) (a : TotalAssignment) (d f : Bool) (t : I) :
    ray (move z a d f t).1=walk f t ∧ separation (move z a d f t)=walk f t ∧
    ray (move z a d f t).2= -walk f t := by
  refine ⟨rfl,?_,?_⟩
  · simp only [separation,move,route,atX,atY,flip,ite_true,ite_false,Bool.false_eq_true,walk]
    congr 1 <;> ring
  simp only [ray,move,route,atX,atY,flip,ite_true,walk,xy]
  push_cast;ring

theorem no_center (h : p∈cube (form true z)) : ray p≠0 := by
  rw [ray,Ne,Complex.ext_iff,Spot.Ordered.Screen.xy_re,Spot.Ordered.Screen.xy_im,
    Complex.zero_re,Complex.zero_im]
  intro e
  rcases outline h with l|l|l|l <;> linarith

theorem start (f : Bool) : walk f 0=1 := by simp [walk,initial,xy]
theorem finish_walk (f : Bool) : walk f 1= -1 := by simp [walk,terminal,xy]
theorem avoids (f : Bool) (t : I) : rotation f*walk f t∈Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases a : t=0
  · subst t;rw [start,mul_one];cases f <;> norm_num [rotation]
  by_cases b : t=1
  · subst t;rw [finish_walk];cases f <;> norm_num [rotation]
  have v : late t<early t :=
    travel (lt_of_le_of_ne t.2.1 (Ne.symm (fun e => a (Subtype.ext e))))
      (lt_of_le_of_ne t.2.2 (fun e => b (Subtype.ext e)))
  left
  cases f <;> simp [rotation,walk,read,Complex.mul_re] <;> linarith

theorem half (f : Bool) : advance (walk f) (angular (B2.step f)) := by
  have n : rotation f≠0 := by cases f <;> simp [rotation,Complex.I_ne_zero]
  apply (adv_scale n).mpr
  have h := adv_slit (continuous_const.mul (walk_c f)) (avoids f)
  have e : Complex.log (rotation f*walk f 1)-Complex.log (rotation f*walk f 0)=
      angular (B2.step f) := by
    rw [start,finish_walk]
    cases f <;> simp [rotation,Complex.log_I,Complex.log_neg_I,angular,B2.step] <;> ring
  rw [←e];exact h
theorem nonzero (f : Bool) (t : I) : walk f t≠0 :=
  fun h => Complex.slitPlane_ne_zero (avoids f t) (by rw [h,mul_zero])

theorem distinct (z : W) (a : TotalAssignment) (d f : Bool) (t : I) :
    (move z a d f t).1≠(move z a d f t).2 := by
  intro e
  have m := (relation z a d f t).2.1
  rw [separation,e] at m
  exact nonzero f t (by rw [←m];simp [xy])
theorem real (h : plant z a) (d f : Bool) (t : I) :
    validAt d z (move z a d f t) :=
  ⟨actual_route h _ _ _ _,actual_route h _ _ _ _,distinct _ _ _ _ _⟩
theorem angle (z : W) (a : TotalAssignment) (d f : Bool) :
    advance (separation ∘ move z a d f) (angular (B2.step f)) := by
  have e : separation ∘ move z a d f=walk f := funext fun t => (relation _ _ _ _ _).2.1
  rw [e];exact half _
end
end KnotRoundTrip.Next.Square
