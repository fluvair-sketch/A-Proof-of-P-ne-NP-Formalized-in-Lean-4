import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs

/-! Classification for any joint path written in the two meridians.
The exponent pair in State is the first column of the integral Burau
matrix at q=-1. The word can be freely reduced while that column is
tracked. Zero in the lower coordinate forces a pure X power. -/
namespace KnotRoundTrip.Next.JointLink.Path
noncomputable section

abbrev Word := List (Bool × ℤ)
variable {G : Type} [Group G]
def paint (x y : G) : Word → G
  | [] => 1
  | (true,k)::w => x^k*paint x y w
  | (false,k)::w => y^k*paint x y w
def walk : Word → ℤ × ℤ
  | [] => (1,0)
  | (true,k)::w => ((walk w).1+2*k*(walk w).2,(walk w).2)
  | (false,k)::w => ((walk w).1,(walk w).2-2*k*(walk w).1)

theorem forward {u v k : ℤ} (h : |v| < |u|) (ne : k≠0) :
    |u| < |v+2*k*u| := by
  have l : 1≤|k| := Int.add_one_le_of_lt (abs_pos.mpr ne)
  have size : 2*|u|≤|2*k*u| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2)]
    have s := mul_le_mul_of_nonneg_right l (abs_nonneg u)
    linarith
  have j := abs_add_le (v+2*k*u) (-v)
  rw [←sub_eq_add_neg,add_sub_cancel_left,abs_neg] at j
  omega

theorem side {u v k : ℤ} (h : |v| < |u|) (ne : k≠0) :
    |u| < |v-2*k*u| := by
  convert forward h (neg_ne_zero.mpr ne) using 2
  ring

/-- The top two powers have been separated. A new Y power can either
combine at the top or place a fresh syllable after a strict cone change. -/
inductive State (x y : G) : G → ℤ → ℤ → Prop
  | flat (l : ℤ) : State x y (x^l) 1 0
  | bend {g : G} {u v : ℤ} (s : State x y g u v) (wide : |v| < |u|)
    (l k : ℤ) (ne : k≠0) :
      State x y (x^l*(y^k*g)) (u+2*l*(v-2*k*u)) (v-2*k*u)

variable {x y g : G} {u v : ℤ}
theorem push (s : State x y g u v) (m : ℤ) :
    State x y (x^m*g) (u+2*m*v) v := by
  cases s with
  | flat l =>
    rw [←zpow_add,mul_zero,add_zero]
    exact State.flat _
  | @bend g u v h w l k ne =>
    rw [←mul_assoc,←zpow_add,show u+2*l*(v-2*k*u)+2*m*(v-2*k*u)=
      u+2*(m+l)*(v-2*k*u) by ring]
    exact State.bend h w _ _ ne

theorem across (s : State x y g u v) (m : ℤ) :
    State x y (y^m*g) u (v-2*m*u) := by
  by_cases z : m=0
  · simpa [z] using s
  have start {g : G} {u v : ℤ} (a : State x y g u v) (w : |v| < |u|) :
      State x y (y^m*g) u (v-2*m*u) := by
    simpa using (State.bend a w 0 m z)
  cases s with
  | flat l => exact start (.flat _) (by decide)
  | @bend g u v h w l k ne =>
    by_cases zero : l=0
    · subst l
      simp only [zpow_zero,one_mul,mul_zero,zero_mul,add_zero,←mul_assoc,←zpow_add]
      rw [show v-2*k*u-2*m*u=v-2*(m+k)*u by ring]
      by_cases no : m+k=0
      · simpa [no] using h
      simpa using (State.bend h w 0 (m+k) no)
    exact start (.bend h w l k ne) (forward (side w ne) zero)

theorem tracked (x y : G) (w : Word) :
    State x y (paint x y w) (walk w).1 (walk w).2 := by
  induction w with
  | nil => simpa [paint,walk] using (State.flat (x:=x) (y:=y) 0)
  | cons t w ih =>
    obtain ⟨_|_,k⟩ := t
    · exact across ih k
    exact push ih k

theorem flat (x y : G) (w : Word) (h : (walk w).2=0) :
    ∃ k : ℤ, paint x y w=x^k := by
  have q : ∀ g u v, State x y g u v → v=0 → ∃ k : ℤ, g=x^k := by
    intro g u v s t
    cases s with
    | flat n => exact ⟨n,rfl⟩
    | bend _ w _ _ ne =>
      have e := side w ne
      rw [t,abs_zero] at e
      exact (not_lt_of_ge (abs_nonneg _) e).elim
  exact q _ _ _ (tracked x y w) h

end
end KnotRoundTrip.Next.JointLink.Path
