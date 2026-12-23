import SpotActive

/-! The continuous map between the geometric realizations. Keep
exactly the public witness coordinates. All other entries have a
canonical zero section, including unused witness positions. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (width vertex trim zero)
open Chambers.Geo (Space unit corner cube pick draw)
open TapeCuts (skip)
open scoped Classical
noncomputable section

def proj (z : W) (p : Space) : Space := fun i => if i<n z then p (i+cut z) else 0
def put (z : W) (y : Space) : Space := fun i => if i<cut z then 0 else y (i-cut z)
def fiber (s : Bool) (z : W) (y : Space) := {p | p∈cube (form s z) ∧ proj z p=y}

variable {s : Bool} {z : W} {p y : Space} {a : TotalAssignment}
theorem continuous_maps (z : W) : Continuous (proj z) ∧ Continuous (put z) := by
  constructor
  · refine continuous_pi fun i => ?_
    by_cases h : i<n z
    · simp only [proj,ite_eq_left h];exact continuous_apply _
    simp only [proj,ite_eq_right h];exact continuous_const
  refine continuous_pi fun i => ?_
  by_cases h : i<cut z
  · simp only [put,ite_eq_left h];exact continuous_const
  simp only [put,ite_eq_right h];exact continuous_apply _

theorem base_point (p : Space) (z : W) (b : TotalAssignment)
    (h : corner (proj z p) b) :
    ∃ a, corner p a ∧ project z a=b := by
  let a := fun i => if window z i then b (i-cut z) else pick p i
  refine ⟨a,fun i => ?_,?_⟩
  · by_cases w : window z i
    · have u : i-cut z<n z := by unfold window at w;omega
      have v := h (i-cut z)
      rw [proj,ite_eq_left u, Nat.sub_add_cancel w.1] at v
      simpa only [a,ite_eq_left w] using v
    simpa only [a,ite_eq_right w] using Chambers.Geo.round p i
  funext i
  by_cases v : i<n z
  · rw [visible z a i v]
    have w : window z (i+cut z) := ⟨by omega,by omega⟩
    simp only [a,ite_eq_left w,Nat.add_sub_cancel]
  have t := (h i).1 (ite_eq_right v)
  simp only [project,trim,ite_eq_right v,t]

theorem projects (h : p∈cube (form s z)) : proj z p∈cube (expand z) := by
  refine ⟨fun i => ?_,fun b d => ?_⟩
  · by_cases v : i<n z
    · rw [proj,ite_eq_left v];exact h.1 _
    rw [proj,ite_eq_right v];exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨a,v,rfl⟩ := base_point p z b d
  exact shown (h.2 a v)

theorem home (s : Bool) (h : y∈cube (expand z)) :
    put z y∈fiber s z y := by
  refine ⟨⟨fun i => ?_,fun a d => ?_⟩,?_⟩
  · by_cases l : i<cut z
    · rw [put,ite_eq_left l];exact ⟨le_rfl,zero_le_one⟩
    rw [put,ite_eq_right l];exact h.1 _
  · have c : corner y (skip (cut z) a) := by
      intro i
      have b := d (i+cut z)
      simpa [put,skip] using b
    have u : write z (skip (cut z) a)=a := by
      funext i
      by_cases t : i<cut z
      · rw [write,ite_eq_left t];exact ((d i).1 (ite_eq_left t)).symm
      rw [write,ite_eq_right t,skip,Nat.sub_add_cancel (le_of_not_gt t)]
    exact u ▸ (written s (h.2 _ c)).1
  funext i
  by_cases t : i<n z
  · simp [proj,t,put]
  rw [proj,ite_eq_right t];exact (Chambers.Geo.finite_support h i (le_of_not_gt t)).symm

theorem onto (s : Bool) (z : W) (y : Space) :
    (fiber s z y).Nonempty ↔ y∈cube (expand z) := by
  constructor
  · rintro ⟨p,h,rfl⟩;exact projects h
  exact fun h => ⟨_,home s h⟩

theorem vertices (z : W) (a : TotalAssignment) : proj z (draw a)=draw (project z a) := by
  funext i
  by_cases h : i<n z
  · simp only [proj,ite_eq_left h,draw,visible _ _ _ h]
  simp only [proj,project,trim,draw,ite_eq_right h,Bool.false_eq_true,ite_false]

theorem at_zero (z : W) : put z 0=0 := by funext i;simp [put]
theorem bottom : draw zero=0 := by funext i;simp [draw,zero]
theorem panel_base (x : W) : (0:Space)∈cube (expand (NameSwap.panel x)) := by
  rw [←bottom]
  exact Chambers.Geo.include_vertex ⟨fun _ _ => rfl,NameSwap.blank x⟩

end
end KnotRoundTrip.Next.Spot
