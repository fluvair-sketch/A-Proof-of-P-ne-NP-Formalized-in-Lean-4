import ScreenWinding

/-! Decode every nonzero complex displacement to two distinct
points of the chosen square. On our curves this operation is
literally inverse, including at both Boolean endpoints. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section
variable {w : W} {i : ℕ}

def cap01 (x : ℝ) := max 0 (min 1 x)
theorem cap_ok (x : ℝ) : in01 (cap01 x) :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
theorem cap_eq {x : ℝ} (h : in01 x) : cap01 x=x := by
  rw [cap01,min_eq_right h.2,max_eq_right h.1]
theorem cap_off {x : ℝ} (h : x≤0) : cap01 x=0 :=
  max_eq_left ((min_le_right _ _).trans h)
theorem cap_on {x : ℝ} (h : 0 < x) : 0 < cap01 x :=
  lt_of_lt_of_le (lt_min zero_lt_one h) (le_max_right _ _)
theorem cap_c : Continuous cap01 := continuous_const.max (continuous_const.min continuous_id)

theorem left_test {r : ℝ} (p : 0 < r) : cap01 ((1-r)/2)<cap01 ((1+r)/2) := by
  apply lt_trans (b:=1/2)
  · exact max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith))
  exact lt_of_lt_of_le (lt_min (by norm_num) (by linarith)) (le_max_right _ _)

theorem re_test {r : ℝ} (e : cap01 ((1-r)/2)=cap01 ((1+r)/2)) : r=0 := by
  rcases lt_trichotomy r 0 with h|h|h
  · have t := left_test (neg_pos.mpr h)
    rw [sub_neg_eq_add,←sub_eq_add_neg] at t
    exact (t.ne e.symm).elim
  · exact h
  exact ((left_test h).ne e).elim

theorem im_test {r : ℝ} (e : cap01 r=cap01 (-r)) : r=0 := by
  rcases lt_trichotomy r 0 with h|h|h
  · exact ((cap_on (neg_pos.mpr h)).ne ((cap_off h.le).symm.trans e)).elim
  · exact h
  exact ((cap_on h).ne ((cap_off (neg_nonpos.mpr h.le)).symm.trans e.symm)).elim

def decoded (i : ℕ) (v : ℂ) : Pair :=
  (sheet i (cap01 ((1-v.re)/2)) (cap01 v.im),
   sheet i (cap01 ((1+v.re)/2)) (cap01 (-v.im)))

theorem decoded_c (i : ℕ) : Continuous (decoded i) :=
  (sheet_cont i (cap_c.comp ((continuous_const.sub Complex.continuous_re).div_const _))
    (cap_c.comp Complex.continuous_im)).prodMk
    (sheet_cont i (cap_c.comp ((continuous_const.add Complex.continuous_re).div_const _))
      (cap_c.comp Complex.continuous_im.neg))

theorem decoded_planar (u : axis w i) {v : ℂ} (h : v≠0) : planar w i (decoded i v) := by
  refine ⟨sheet_ok u (cap_ok _) (cap_ok _),sheet_ok u (cap_ok _) (cap_ok _),
    sheet_flat u.1 _ _,sheet_flat u.1 _ _,?_⟩
  by_contra d
  simp only [seen,decoded,sheet_switch,sheet_axis u.1,not_or,not_not] at d
  exact h (Complex.ext (re_test d.1) (im_test d.2))

def arch_pair (i : ℕ) (p : Pair) :=
  p.1 2+p.2 2=1 ∧ (p.1 i=0 ∨ p.2 i=0)

theorem on_arch (u : axis w i) (s : Bool) (l : B2.Diagram) (t : I) :
    arch_pair i (walk w i s l t) := by
  change arch_pair i (record w i (follow w s l t))
  induction l generalizing s t with
  | nil =>
    change arch_pair i (record w i (pairAt s))
    rw [stationary,pairAt,←base_sheet i,←peak_sheet i]
    cases s <;> simp [arch_pair,sheet_switch,sheet_axis u.1]
  | cons b l ih =>
    change arch_pair i (record w i (((leg w s b).trans (follow w (!s) l)) t))
    rw [_root_.Path.trans_apply]
    split
    · have h := (spare_axis w).1
      cases s <;> cases b <;>
        simp [arch_pair,record,swapHeight,leg,Ordered.u,Ordered.v,original,
          sheet_switch,sheet_axis u.1,sheet_axis h,pathL,pathR,arch]
    exact ih _ _

theorem restored (u : axis w i) (s : Bool) (l : B2.Diagram) (t : I) :
    decoded i (diff i (walk w i s l t))=walk w i s l t := by
  let p := walk w i s l t
  obtain ⟨a,b,c,d,_⟩ : planar w i p := all_planar u _ _ _
  obtain ⟨x,y⟩ : arch_pair i p := on_arch u _ _ _
  have r : (1-(p.2 2-p.1 2))/2=p.1 2 := by linarith
  have m : (1+(p.2 2-p.1 2))/2=p.2 2 := by linarith
  have z : cap01 (p.1 i-p.2 i)=p.1 i ∧ cap01 (-(p.1 i-p.2 i))=p.2 i := by
    rcases y with e|e
    · rw [e,zero_sub,neg_neg,cap_off (neg_nonpos.mpr (b.1 i).1),cap_eq (b.1 _)]
      exact ⟨rfl,rfl⟩
    rw [e,sub_zero,cap_eq (a.1 _),cap_off (neg_nonpos.mpr (a.1 i).1)]
    exact ⟨rfl,rfl⟩
  change decoded i (diff i p)=p
  simp only [decoded,diff,xy_re,xy_im,r,m,z.1,z.2,cap_eq (a.1 2),cap_eq (b.1 2)]
  exact Prod.ext c d

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
