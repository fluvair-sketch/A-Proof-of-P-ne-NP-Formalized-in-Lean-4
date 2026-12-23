import ScreenDecode
import ScreenBlend

/-! A square sweeping the boundary of an ordinary solid 3-cube.
Opposite points differ by a full unit in at least one coordinate. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

abbrev Triple := ℝ × ℝ × ℝ
def flip (q : Triple) : Triple := (1-q.1,1-q.2.1,1-q.2.2)
def box3 (q : Triple) := in01 q.1 ∧ in01 q.2.1 ∧ in01 q.2.2
def endValue (x : ℝ) := x=0 ∨ x=1
def border (q : Triple) := endValue q.1 ∨ endValue q.2.1 ∨ endValue q.2.2

theorem flip_twice (q : Triple) : flip (flip q)=q := by simp [flip]
theorem on_other {q : Triple} (h : box3 q) : box3 (flip q) := by
  have f {x : ℝ} (t : in01 x) : in01 (1-x) :=
    ⟨sub_nonneg.mpr t.2,sub_le_self _ t.1⟩
  exact ⟨f h.1,f h.2.1,f h.2.2⟩
theorem flip_c : Continuous flip := by unfold flip;fun_prop

def run (t : I) : ℝ := cap01 (3*(t:ℝ)-1)
def span01 (t : I) : ℝ := cap01 (3*min (t:ℝ) (1-(t:ℝ)))
def spanI (t : I) : I := ⟨span01 t,cap_ok _⟩
theorem run_c : Continuous run := by unfold run;exact cap_c.comp (by fun_prop)
theorem span_c : Continuous span01 := by unfold span01;exact cap_c.comp (by fun_prop)
theorem spanI_c : Continuous spanI := span_c.subtype_mk _

theorem cap_full {x : ℝ} (p : 1≤x) : cap01 x=1 := by
  rw [cap01,min_eq_left p,max_eq_right zero_le_one]

theorem run_reverse (t : I) : run (σ t)=1-run t := by
  simp only [run,unitInterval.coe_symm_eq]
  rcases le_or_gt (3*(t:ℝ)-1) 0 with h|h
  · rw [cap_off h,cap_full (by linarith),sub_zero]
  rcases le_or_gt 1 (3*(t:ℝ)-1) with k|k
  · rw [cap_full k,cap_off (by linarith),sub_self]
  rw [cap_eq (show in01 (3*(1-(t:ℝ))-1) from ⟨by linarith,by linarith⟩),
    cap_eq ⟨h.le,k.le⟩]
  ring

theorem span_reverse (t : I) : span01 (σ t)=span01 t := by simp [span01,min_comm]

theorem full_or_end (t : I) : endValue (run t) ∨ span01 t=1 := by
  rcases le_or_gt (3*(t:ℝ)-1) 0 with l|l
  · exact .inl (.inl (cap_off l))
  rcases le_or_gt 1 (3*(t:ℝ)-1) with h|h
  · exact .inl (.inr (cap_full h))
  right
  apply cap_full
  rcases le_total (t:ℝ) (1-(t:ℝ)) with p|p
  · rw [min_eq_left p];linarith
  rw [min_eq_right p];linarith

def shell (x : I × I) : Triple :=
  (run x.2,blend (spanI x.2) (1/2) (run x.1),
    blend (spanI x.2) (1/2) ((1+span01 x.1)/2))

theorem shell_c : Continuous shell := by
  refine (run_c.comp continuous_snd).prodMk
    ((blend_c (spanI_c.comp continuous_snd) continuous_const (run_c.comp continuous_fst)).prodMk
      (blend_c (spanI_c.comp continuous_snd) continuous_const ?_))
  exact (continuous_const.add (span_c.comp continuous_fst)).div_const _

theorem shell_ok (s t : I) : box3 (shell (s,t)) ∧ border (shell (s,t)) := by
  have m : in01 (1/2) := by constructor <;> norm_num
  have n : in01 (span01 s) := cap_ok _
  have h : in01 ((1+span01 s)/2) := by
    obtain ⟨a,b⟩ := n
    constructor <;> linarith
  refine ⟨⟨cap_ok _,blend_ok _ m (cap_ok _),blend_ok _ m h⟩,?_⟩
  rcases full_or_end t with k|k
  · exact .inl k
  have f : spanI t=1 := Subtype.ext k
  simp only [border,shell,f,blend1]
  rcases full_or_end s with a|a
  · exact .inr (.inl a)
  exact .inr (.inr (.inr (by rw [a];norm_num)))

theorem shell_left (s : I) : shell (s,0)=shell (0,0) := by
  have a : spanI 0=0 := Subtype.ext (by norm_num [spanI,span01,cap01])
  simp only [shell,a,blend0]
theorem shell_right (s : I) : shell (s,1)=shell (0,1) := by
  have a : spanI 1=0 := Subtype.ext (by norm_num [spanI,span01,cap01])
  simp only [shell,a,blend0]

theorem opposite (t : I) : shell (1,t)=flip (shell (0,σ t)) := by
  have a : run 0=0 := by norm_num [run,cap01]
  have b : run 1=1 := by norm_num [run,cap01]
  have d : span01 0=0 := by norm_num [span01,cap01]
  have e : span01 1=0 := by norm_num [span01,cap01]
  simp only [shell,flip,blend,spanI,span_reverse,a,b,d,e,run_reverse,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
