import TurnVelocity

/-! The unabridged trajectory really has separation ≥1/2. Its exact
timing costs much more than preserving just the winding, since even
an inactive leaf moves out and comes back. -/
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

open Spot.Ordered (Pair follow pairAt leg)
open Spot.Ordered.Screen (diff arc record sheet_axis sheet_switch)
open Coherence.High (strand delta)
open Spot (spare)
open Spot.Ordered.Screen (Z)
def projected (w : W) (n : ℕ) (p : W → Bool) := delta w ∘ circuit w n p
def close (f g : I → ℂ) (r : ℝ) := ∀ t, dist (f t) (g t)≤r

theorem arc_norm (b : Bool) (t : I) : 1/2≤‖arc b t‖ ∧ ‖arc b t‖≤1 := by
  let u := (1-2*(t:ℝ))^2
  have e : ‖arc b t‖^2=((1+u)/2)^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    cases b <;> simp [arc,Spot.Ordered.arch,u] <;> ring
  have v : 0≤u := sq_nonneg _
  have a : u≤1 := by
    have g := mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
    unfold u;nlinarith
  have r := (sq_eq_sq₀ (norm_nonneg (arc b t)) (by linarith : 0≤(1+u)/2)).mp e
  constructor <;> linarith

theorem unfold_step (w : W) (s b : Bool) (l : Diagram) (t : I) :
    follow w s (b::l) t=((leg w s b).trans (follow w (!s) l)) t := rfl

theorem original (w : W) (s : Bool) (l : Diagram) (t : I) :
    1/2≤‖diff (spare (Z w)) (follow w s l t)‖ ∧
      ‖diff (spare (Z w)) (follow w s l t)‖≤1 := by
  induction l generalizing s t with
  | nil =>
    rw [show follow w s [] t=pairAt s from rfl,Spot.Ordered.Screen.pair_diff
      (Spot.Ordered.Screen.spare_axis w).1]
    cases s <;> norm_num [Spot.Ordered.Screen.sign]
  | cons b l ih =>
    rw [unfold_step,_root_.Path.trans_apply]
    split
    · rw [Spot.Ordered.Screen.leg_read]
      split
      · rw [norm_neg];exact arc_norm _ _
      exact arc_norm _ _
    exact ih _ _

theorem observed (h : 8≤w.length) (s : Bool) (l : Diagram) (t : I) :
    delta w (strand w s l t)=diff (spare (Z w)) (follow w s l t) := by
  have a := (Coherence.High.axes h).1
  rw [strand,Function.comp_apply,Coherence.High.pushed]
  simp only [Spot.Ordered.Screen.walk,Function.comp_apply,diff,record,
    Spot.Ordered.Screen.swapHeight,sheet_switch,sheet_axis a.1]

theorem actual (h : 8≤w.length) (n : ℕ) (p : W → Bool) (t : I) :
    1/2≤‖projected w n p t‖ ∧ ‖projected w n p t‖≤1 := by
  induction n generalizing p t with
  | zero =>
    change 1/2≤‖delta w (strand w false (row (p [])) t)‖ ∧
      ‖delta w (strand w false (row (p [])) t)‖≤1
    rw [observed h];exact original _ _ _ _
  | succ n ih =>
    rw [projected,Function.comp_apply,circuit,_root_.Path.trans_apply]
    split <;> exact ih _ _

def mid : I := ⟨1/2,by constructor <;> norm_num⟩

theorem stops (h : 8≤w.length) (a : W) (p : W → Bool) :
    projected w a.length p (locate a 0)=1 ∧ projected w a.length p (locate a mid)= -1 := by
  have e (t) : projected w a.length p (locate a t)=diff (spare (Z w))
      (follow w false (row (p a)) t) := by
    rw [projected,Function.comp_apply,local_value]
    exact observed h false _ _
  rw [e,e,_root_.Path.source,Spot.Ordered.Screen.pair_diff (Spot.Ordered.Screen.spare_axis w).1]
  refine ⟨rfl,?_⟩
  rw [row,unfold_step,_root_.Path.trans_apply,dite_eq_left (show (mid:ℝ)≤1/2 from le_rfl),
    Spot.Ordered.Screen.leg_read]
  simp [mid,arc,Spot.Ordered.arch,Spot.Ordered.Screen.xy]

end
end KnotRoundTrip.Next.Turns
