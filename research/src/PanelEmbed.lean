import PanelSimplex

/-! Construct a full point in the observed cube from a triangle point. The coordinate thresholds are staggered so every active arrow ends at a coordinate already equal to one. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

namespace Geo
open unitInterval
open scoped ContinuousMap
variable {L : Layout n m} {H : Sheet n} {e : Test n} {s : Bool}

def wave (r : ℝ) (v : Triple) (j : Lane) := clip (15*v j-(4-r))
def enabled (s : Bool) (j : Lane) := j≠2 ∨ s=true
def level (s : Bool) (r : ℝ) (v : Triple) (j : Lane) :=
  if enabled s j then wave r v j else 0
theorem step {r z : ℝ} {v : Triple} {j : Lane}
    (d : r+1≤z) (k : wave r v j≠0) : wave z v j=1 := by
  have t := rise k
  exact top (by linarith)
theorem first {v : Triple} {j : Lane} (h : 1/3≤v j) : wave 0 v j=1 :=
  top (by linarith)
theorem absent {r : ℝ} {v : Triple} {j : Lane} (g : r≤4) (h : v j=0) :
    wave r v j=0 := bottom (by rw [h];linarith)
theorem enter {r : ℝ} {v : Triple} {j : Lane} (h : level s r v j≠0) :
    enabled s j ∧ wave r v j≠0 := by
  unfold level at h
  split at h
  · exact ⟨by assumption,h⟩
  contradiction

def base (s : Bool) (v : Triple) (i : Fin 11) : ℝ :=
  match i.val with
  | 0 => color s
  | 1 => wave 1 v 0
  | 2 => wave 1 v 1
  | 5 => wave 1 v 2
  | 6 => 1
  | 7 => level s 2 v 2
  | 8 => wave 0 v 0
  | 9 => wave 0 v 1
  | 10 => wave 0 v 2
  | _ => 0
def fill (L : Layout n m) (e : Test n) (s : Bool) (v : Triple) : Space n m
  | .inl i => if i∈e.val then level s 4 v (Function.invFun (atLane e) i) else 0
  | .inr (.inl i) => base s v i
  | .inr (.inr (k,j,i)) =>
    if k=0 then color (decide ((L (atLane e j)).1=i)) else
    if k=1 then color (decide ((L (atLane e j)).2=i)) else
    if (L (atLane e j)).1=i then level s 3 v j else 0

variable {v : Triple} {j : Lane} {i : Fin n}
theorem data_eq (L : Layout n m) (e : Test n) (s : Bool) (v : Triple) (j : Lane) :
    fill L e s v (data (atLane e j))=level s 4 v j := by
  simp only [fill,data,ite_eq_left ((membership e _).mpr ⟨j,rfl⟩),
    Function.leftInverse_invFun (atLane e).injective j]
theorem data_src (h : fill L e s v (data i)≠0) :
    ∃ j, i=atLane e j ∧ level s 4 v j≠0 := by
  have z : i∈e.val := by
    by_contra t
    exact h (by simp [data,fill,t])
  obtain ⟨r,k⟩ := (membership e i).mp z
  subst i
  exact ⟨r,rfl,by rwa [data_eq] at h⟩
theorem flag_eq (L : Layout n m) (e : Test n) (s : Bool) (v : Triple) (j : Lane) :
    fill L e s v (flag j)=wave 0 v j := by fin_cases j <;> rfl
theorem arm_eq (L : Layout n m) (e : Test n) (s : Bool) (v : Triple) (j : Lane) :
    fill L e s v (arm j)=wave 1 v j := by fin_cases j <;> rfl
theorem feed_eq (L : Layout n m) (e : Test n) (s : Bool) (v : Triple) (j : Lane) :
    fill L e s v (feed j)=level s (if j=2 then 2 else 1) v j := by
  fin_cases j
  · change wave 1 v 0=level s 1 v 0
    exact (ite_eq_left (show enabled s 0 from .inl (by decide))).symm
  · change wave 1 v 1=level s 1 v 1
    exact (ite_eq_left (show enabled s 1 from .inl (by decide))).symm
  rfl
theorem via_eq (L : Layout n m) (e : Test n) (s : Bool) (v : Triple) (j : Lane) (i : Fin m) :
    fill L e s v (via j i)=(if (L (atLane e j)).1=i then level s 3 v j else 0) := rfl
theorem set_fixed (L : Layout n m) (e : Test n) (s : Bool) (v : Triple) :
    fixedAt L e s (fill L e s v) := ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem range_color (z : Bool) : 0≤color z ∧ color z≤1 := by cases z <;> norm_num [color]
theorem range_level (s : Bool) (r : ℝ) (v : Triple) (j : Lane) :
    0≤level s r v j ∧ level s r v j≤1 := by
  unfold level;split
  · exact bounds _
  exact ⟨le_rfl,zero_le_one⟩
theorem within (L : Layout n m) (e : Test n) (s : Bool) (v : Triple) :
    interval (fill L e s v) := by
  rintro (i|i|⟨k,j,r⟩)
  · simp only [fill];split
    · exact range_level _ _ _ _
    exact ⟨le_rfl,zero_le_one⟩
  · fin_cases i <;> simp only [fill,base] <;>
      first | exact range_color _ | exact bounds _ | exact range_level _ _ _ _ | norm_num
  simp only [fill]
  split_ifs <;> first | exact range_color _ | exact range_level _ _ _ _ | norm_num

end Geo

end
end KnotRoundTrip.Next.Shore.Panel
