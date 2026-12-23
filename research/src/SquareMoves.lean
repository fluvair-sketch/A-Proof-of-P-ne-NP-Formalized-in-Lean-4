import SquarePanel
import ScreenTurn
import SlotWinding

/-! Three unit-duration moves from 000 to 111. X or Y changes
first. The hidden bit Z changes while the observed pair is held
at 10 or 01. The complementary traveler goes the other way. -/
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

open Flags (clamp)
abbrev Pair := Space × Space
def early (t : I) := clamp (3*t)
def middle (t : I) := clamp (3*t-1)
def late (t : I) := clamp (3*t-2)
def read (f : Bool) (t : I) := if f then early t else late t
def flip (s : Bool) (x : ℝ) := if s then 1-x else x
def route (z : W) (a : TotalAssignment) (d f s : Bool) (t : I) :=
  sheet z a (flip s (read f t)) (flip s (read (!f) t))
    (if d then flip s (middle t) else 0) 0
def move (z : W) (a : TotalAssignment) (d f : Bool) (t : I) : Pair :=
  (route z a d f false t,route z a d f true t)
def validAt (d : Bool) (z : W) (p : Pair) :=
  p.1∈fiber d z 0 ∧ p.2∈fiber d z 0 ∧ p.1≠p.2

theorem initial (f : Bool) : read f 0=0 := by
  cases f <;> norm_num [read,early,late,clamp]
theorem terminal (f : Bool) : read f 1=1 := by
  cases f <;> norm_num [read,early,late,clamp]
theorem m0 : middle 0=0 := by norm_num [middle,clamp]
theorem m1 : middle 1=1 := by norm_num [middle,clamp]

theorem lead {t : I} (h : early t≠1) : middle t=0 :=
  Flags.start (sub_nonpos.mpr (le_of_not_ge (fun e => h (Flags.stop e))))
theorem finish {t : I} (h : late t≠0) : middle t=1 := by
  have r : ¬3*(t:ℝ)-2≤0 := fun e => h (Flags.start e)
  exact Flags.stop (by linarith)
theorem travel {t : I} (l : 0<(t:ℝ)) (h : (t:ℝ)<1) : late t < early t := by
  by_cases q : 1≤3*(t:ℝ)
  · rw [early,Flags.stop q]
    unfold late clamp
    exact max_lt zero_lt_one (min_lt_of_right_lt (by linarith))
  have e : 3*(t:ℝ)-2≤0 := by linarith
  rw [late,Flags.start e]
  unfold early clamp
  exact lt_of_lt_of_le (lt_min zero_lt_one (by linarith)) (le_max_right _ _)

theorem flip_ok {x : ℝ} (s) (h : Flags.unit x) : Flags.unit (flip s x) := by
  cases s
  · exact h
  exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
theorem legal (d f s : Bool) (t : I) :
    permitted d (flip s (read f t)) (flip s (read (!f) t))
      (if d then flip s (middle t) else 0) := by
  have k (g : Bool) (u : read g t≠1) (v : read (!g) t≠1) : middle t=0 := by
    cases g;exact lead v;exact lead u
  have b (g : Bool) (u : read g t≠0) (v : read (!g) t≠0) : middle t=1 := by
    cases g;exact finish u;exact finish v
  cases d
  · exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  cases s
  · exact ⟨k f,b f⟩
  change (1-read f t≠1 → 1-read (!f) t≠1 → 1-middle t=0) ∧
    (1-read f t≠0 → 1-read (!f) t≠0 → 1-middle t=1)
  constructor
  · intro x y;rw [b f (by intro e;rw [e,sub_zero] at x;contradiction)
      (by intro e;rw [e,sub_zero] at y;contradiction),sub_self]
  intro x y;rw [k f (sub_ne_zero.mp x).symm (sub_ne_zero.mp y).symm,sub_zero]

theorem read_unit (f : Bool) (t : I) : Flags.unit (read f t) := by
  cases f <;> exact Flags.bounded _
theorem actual_route (h : plant z a) (d f s : Bool) (t : I) : route z a d f s t∈fiber d z 0 :=
  valid h (flip_ok _ (read_unit _ _)) (flip_ok _ (read_unit _ _))
    (by split;exact flip_ok _ (Flags.bounded _);exact ⟨le_rfl,zero_le_one⟩)
    ⟨le_rfl,zero_le_one⟩ (legal d f s t)

theorem c_early : Continuous early :=
  Flags.clip.comp (continuous_const.mul continuous_subtype_val)
theorem c_middle : Continuous middle :=
  Flags.clip.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
theorem c_late : Continuous late :=
  Flags.clip.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
theorem c_read (f : Bool) : Continuous (read f) := by cases f;exact c_late;exact c_early
theorem c_flip (s : Bool) : Continuous (flip s) := by
  cases s;exact continuous_id;exact continuous_const.sub continuous_id

theorem route_c (z : W) (a : TotalAssignment) (d f s : Bool) : Continuous (route z a d f s) := by
  apply continuous_sheet
  · exact (c_flip _).comp (c_read _)
  · exact (c_flip _).comp (c_read _)
  · cases d;exact continuous_const;exact (c_flip _).comp c_middle
  exact continuous_const
theorem move_c (z : W) (a : TotalAssignment) (d f : Bool) : Continuous (move z a d f) :=
  (route_c _ _ _ _ _).prodMk (route_c _ _ _ _ _)

theorem opposite (z : W) (a : TotalAssignment) (d f r : Bool) :
    route z a d f false 0=route z a d r true 1 ∧ route z a d f true 0=route z a d r false 1 := by
  simp only [route,initial,terminal,m0,m1,flip,ite_true,ite_false,Bool.false_eq_true,sub_zero,
    sub_self,and_self]
theorem same_ends (z : W) (a : TotalAssignment) (d f g : Bool) :
    move z a d f 0=move z a d g 0 ∧ move z a d f 1=move z a d g 1 := by
  simp only [move,route,initial,terminal,and_self]
end
end KnotRoundTrip.Next.Square
