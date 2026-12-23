import ScreenDecode
import ScreenEscape

/-! Classification for the given word paths. With the two-coordinate
noncollision condition, the integer exponent is necessary and
sufficient. With only full-state noncollision, only the endpoint
permutation remains, even allowing a very thin extra interval. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

variable {w : W} {i j : ℕ} {s : Bool} {l k : B2.Diagram}

def bridge (u v : I → ℂ) (x : I × I) :=
  u x.2+((x.1:ℝ):ℂ)*((v x.2-v 0)-(u x.2-u 0))

theorem bridge_c {u v : I → ℂ} (a : Continuous u) (b : Continuous v) :
    Continuous (bridge u v) := by
  unfold bridge
  fun_prop

theorem sufficient (a : axis w i) (h : B2.exp l=B2.exp k) :
    slide (planar w i) (walk w i s l) (walk w i s k) := by
  obtain ⟨u,c,x,e⟩ := count a s l
  obtain ⟨v,r,y,d⟩ := count a s k
  have t : v 1-v 0=u 1-u 0 := by rw [e,d,h]
  have zero : Complex.exp (u 0-v 0)=1 := by
    apply Complex.exp_eq_exp_iff_exp_sub_eq_one.mp
    rw [x,y,Function.comp_apply,Function.comp_apply,(ends _ _ _ _).1,(ends _ _ _ _).1]
  let H := decoded i ∘ Complex.exp ∘ bridge u v
  have at0 (b) : H (0,b)=walk w i s l b := by
    have p : bridge u v (0,b)=u b := by simp [bridge]
    simp only [H,Function.comp_apply,p,x,restored a]
  have at1 (b) : H (1,b)=walk w i s k b := by
    have p : bridge u v (1,b)=v b+(u 0-v 0) := by simp [bridge];ring
    simp only [H,Function.comp_apply,p,Complex.exp_add,zero,mul_one,y,restored a]
  refine ⟨H,(decoded_c _).comp (Complex.continuous_exp.comp (bridge_c c r)),at0,at1,?_,?_,
    fun b => decoded_planar a (Complex.exp_ne_zero _)⟩
  · intro b
    have p : bridge u v (b,0)=u 0 := by simp [bridge]
    simp only [H,Function.comp_apply,p,x,restored a]
  intro b
  have p : bridge u v (b,1)=u 1 := by simp [bridge,t]
  simp only [H,Function.comp_apply,p,x,restored a]

theorem tight (a : axis w i) :
    (slide (planar w i) (walk w i s l) (walk w i s k) ↔ B2.exp l=B2.exp k) ∧
    (slide (projected w i) (walk w i s l) (walk w i s k) ↔ B2.exp l=B2.exp k) ∧
    (slide (seen i) (walk w i s l) (walk w i s k) ↔ B2.exp l=B2.exp k) := by
  have lo := @sufficient w i s l k a
  have mid {f g} (t : slide (planar w i) f g) : slide (projected w i) f g :=
    restrict t (fun _ => apparent)
  have hi {f g} (t : slide (projected w i) f g) : slide (seen i) f g :=
    restrict t (fun _ p => p.2)
  exact ⟨⟨fun t => preserves a (hi (mid t)),lo⟩,⟨fun t => preserves a (hi t),mid ∘ lo⟩,
    ⟨preserves a,hi ∘ mid ∘ lo⟩⟩

theorem parity : finish s l=finish s k ↔ B2.exp l%2=B2.exp k%2 := by
  rw [swap,swap,B2.swap,B2.swap]
  cases s <;> simp [decide_eq_decide] <;> omega

theorem loose (u : axis w i) (h : axis w j) (e : i≠j) :
    (slide (validAt w) (walk w i s l) (walk w i s k) ↔ B2.exp l%2=B2.exp k%2) ∧
    (∀ ε : ℝ, 0 < ε → ε≤1 →
       (slide (thin w j ε) (walk w i s l) (walk w i s k) ↔ B2.exp l%2=B2.exp k%2)) := by
  have f (ε) (a : 0 < ε) (b : ε≤1) := (escape u h e a b s l k).trans parity
  refine ⟨⟨fun p => ?_,fun k => restrict ((f 1 zero_lt_one le_rfl).mpr k) (fun _ t => t.1)⟩,f⟩
  have t := (matching p).2
  rw [(ends _ _ _ _).2,(ends _ _ _ _).2] at t
  exact parity.mp (endpoints_inj t)

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
