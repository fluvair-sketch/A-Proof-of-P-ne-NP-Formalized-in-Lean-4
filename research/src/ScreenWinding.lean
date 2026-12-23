import ScreenTurn

/-! The exponent is forced by the observed trajectories on
the chosen projection. It can change only through a projected
collision (or a change at a labeled endpoint). -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section
open scoped Real

theorem count_original (w : W) (s : Bool) (l : B2.Diagram) :
    advance (diff (spare (Z w)) ∘ follow w s l) (angular (B2.exp l)) := by
  induction l generalizing s with
  | nil =>
    have p := (all_planar (spare_axis w) s [] 0).2.2.2.2
    rw [on_walk] at p
    have z : angular (B2.exp [])=0 := by simp [B2.exp,angular]
    rw [z];exact adv_const (distinct.mpr p)
  | cons b l ih =>
    have e : angular (B2.exp (b::l))=angular (B2.step b)+angular (B2.exp l) := by
      simp [angular,B2.exp,add_mul]
    rw [e]
    exact adv_stack _ (leg w s b) (follow w (!s) l) (leg_cost w s b) (ih _)

theorem count {w : W} {i : ℕ} (a : axis w i) (s : Bool) (l : B2.Diagram) :
    advance (diff i ∘ walk w i s l) (angular (B2.exp l)) := by
  have e : diff i ∘ walk w i s l=diff (spare (Z w)) ∘ follow w s l := by
    funext t
    simp only [walk,Function.comp_apply,diff,record,swapHeight,sheet_switch,sheet_axis a.1]
  rw [e];exact count_original _ _ _

theorem angular_inj : Function.Injective angular := by
  intro m n h
  have p : (π:ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  exact_mod_cast (show (m:ℂ)=n from mul_right_cancel₀ p h)

theorem seen_cost {i : ℕ} {f g : I → Pair} {d : ℂ}
    (p : slide (seen i) f g) (a : advance (diff i ∘ f) d) :
    advance (diff i ∘ g) d := by
  obtain ⟨H,c,l,r,A,B,h⟩ := p
  let F := diff i ∘ H
  have m : (fun t => F (0,t))=diff i ∘ f := by funext t;simp [F,l]
  have n : (fun t => F (1,t))=diff i ∘ g := by funext t;simp [F,r]
  rw [←n]
  refine adv_fixed F ((diff_c _).comp c) (fun x => distinct.mpr (h x)) ?_ ?_ (m ▸ a)
  · intro s;simp [F,A]
  intro s;simp [F,B]

theorem restrict {A B : Pair → Prop} {f g : I → Pair} (p : slide A f g)
    (q : ∀ x, A x → B x) : slide B f g := by
  obtain ⟨H,c,l,r,a,b,h⟩ := p
  exact ⟨H,c,l,r,a,b,fun x => q _ (h x)⟩

theorem preserves {w : W} {i : ℕ} {s : Bool} {l k : B2.Diagram}
    (a : axis w i) (p : slide (seen i) (walk w i s l) (walk w i s k)) :
    B2.exp l=B2.exp k :=
  angular_inj (adv_unique (seen_cost p (count a s l)) (count a s k))

theorem must_meet {w : W} {i : ℕ} {s : Bool} {l k : B2.Diagram} (a : axis w i)
    (e : B2.exp l≠B2.exp k) (H : I × I → Pair) (c : Continuous H)
    (p : ∀ t, H (0,t)=walk w i s l t) (q : ∀ t, H (1,t)=walk w i s k t)
    (f : ∀ r, H (r,0)=walk w i s l 0) (g : ∀ r, H (r,1)=walk w i s l 1) :
    ∃ x, (H x).1 2=(H x).2 2 ∧ (H x).1 i=(H x).2 i := by
  by_contra! u
  exact e (preserves a ⟨H,c,p,q,f,g,fun x =>
    or_iff_not_imp_left.mpr fun h => u x (not_not.mp h)⟩)

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
