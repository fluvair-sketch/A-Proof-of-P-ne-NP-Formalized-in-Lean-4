import PanelEmbed
import PanelProject

/-! Both sides are covered by the same continuous lifting. The side switch cuts just the last path, without adding any observed value from an older formula. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

namespace Geo
open unitInterval
open scoped ContinuousMap
variable {L : Layout n m} {H : Sheet n} {e : Test n} {s : Bool}
    {p q : Space n m} {v : Triple} {j : Lane}

theorem all_links (L : Layout n m) (e : Test n) (s : Bool) (v : Triple) :
    links L e s (fill L e s v) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    rw [arrow,flag_eq,arm_eq]
    exact step (by norm_num)
  · intro g
    change wave 1 v 2≠0 → level s 2 v 2=1
    rw [level,ite_eq_left (show enabled s 2 from .inr g)]
    exact step (by norm_num)
  · intro j
    rw [arrow,feed_eq,via_eq,ite_eq_left rfl]
    intro k
    obtain ⟨d,w⟩ := enter k
    rw [level,ite_eq_left d]
    exact step (by split <;> norm_num) w
  intro j i t
  rw [arrow,via_eq]
  intro k
  split at k
  next g =>
    obtain ⟨d,w⟩ := enter k
    have a := L.injective (Prod.ext g t)
    rw [←a,data_eq,level,ite_eq_left d]
    exact step (by norm_num) w
  contradiction

theorem allowed (L : Layout n m) (e : Test n) (k : v∈triangle (H e && s)) :
    negative H (fill L e s v) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  intro f t h
  have g : f=e := into (fun j => by
    obtain ⟨l,b,_⟩ := data_src (h j)
    exact ⟨l,b⟩)
  subst f
  have w (j) := enter (show level s 4 v j≠0 by simpa only [data_eq] using h j)
  have r : s=true := (w 2).1.resolve_left (fun k => k rfl)
  obtain ⟨i,a⟩ := k.2.2 (Bool.and_eq_true_iff.mpr ⟨t,r⟩)
  exact (w i).2 (absent le_rfl a)
theorem lifted (L : Layout n m) (e : Test n) (k : v∈triangle (H e && s)) :
    fill L e s v∈body L H e s := by
  obtain ⟨i,d⟩ := large (b:=H e && s) ⟨v,k⟩
  exact sufficient (within _ _ _ _) (set_fixed _ _ _ _) (all_links _ _ _ _)
    (allowed L e k) ⟨i,(flag_eq _ _ _ _ _).trans (first d)⟩

theorem wave_c (r : ℝ) (j : Lane) : Continuous (fun v => wave r v j) := by
  unfold wave clip
  have h : Continuous (fun v : Triple => v j) := continuous_apply _
  fun_prop
theorem level_c (s : Bool) (r : ℝ) (j : Lane) : Continuous (fun v => level s r v j) := by
  unfold level;split_ifs
  · exact wave_c _ _
  exact continuous_const
theorem fill_c (L : Layout n m) (e : Test n) (s : Bool) : Continuous (fill L e s) := by
  apply continuous_pi
  rintro (i|i|⟨k,j,r⟩)
  · simp only [fill];split_ifs
    · exact level_c _ _ _
    exact continuous_const
  · fin_cases i <;> simp only [fill,base] <;>
      first | exact continuous_const | exact wave_c _ _ | exact level_c _ _ _
  simp only [fill]
  split_ifs <;> first | exact continuous_const | exact level_c _ _ _

def backMap (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) :
    C(D (H e && s), X L H e s) :=
  ⟨fun y => ⟨_,lifted L e y.2⟩,((fill_c L e s).comp continuous_subtype_val).subtype_mk _⟩

end Geo

end
end KnotRoundTrip.Next.Shore.Panel
