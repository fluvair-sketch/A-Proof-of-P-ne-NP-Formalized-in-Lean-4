import SpotSpare

/-! A continuous section of a two-coordinate view from the recoded
fiber. Only the switch and one identified padding coordinate vary.
The first coordinates of the endpoints still encode 0 and 1. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (vertex zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

def tile (z : W) (a : TotalAssignment) (q : ℝ × ℝ) : Space :=
  fun i => if i=2 then q.1 else if i=spare z then q.2 else draw a i

theorem continuous_tile (z : W) (a : TotalAssignment) : Continuous (tile z a) := by
  refine continuous_pi fun i => ?_
  by_cases m : i=2
  · simp only [tile,ite_eq_left m];exact continuous_fst
  by_cases u : i=spare z
  · simp only [tile,ite_eq_right m,ite_eq_left u];exact continuous_snd
  simp only [tile,ite_eq_right m,ite_eq_right u];exact continuous_const

theorem screen (z : W) (a : TotalAssignment) (q : ℝ × ℝ) :
    view (spare z) (tile z a q)=q := by
  simp [view,tile,(space z).1.ne']

def square (z : W) (a : TotalAssignment) :=
  ∀ q : ℝ × ℝ, q.1∈Set.Icc (0:ℝ) 1 → q.2∈Set.Icc (0:ℝ) 1 →
    tile z a q∈flat z 0

theorem present {z : W} {a : TotalAssignment} (v : vertex (plain z) a)
    (p : project z a=zero) (t : a 2=true) : square z a := by
  intro q hx hy
  refine ⟨⟨fun i => ?_,fun b d => ?_⟩,?_⟩
  · rw [tile]
    split
    · exact hx
    split
    · exact hy
    exact (Chambers.Geo.include_vertex v).1 _
  · refine (rectangle v p t ?_).1
    intro i l r
    exact Chambers.Geo.agree d i (by rw [tile,ite_eq_right l,ite_eq_right r])
  have b : proj z (draw a)=0 := by rw [vertices,p,bottom]
  rw [←b]
  funext i
  by_cases l : i<n z
  · have g : i+cut z≠2 := by have := spacer z;omega
    have m : i+cut z≠spare z := by unfold spare;omega
    simp only [proj,ite_eq_left l,tile,ite_eq_right g,ite_eq_right m]
  simp only [proj,ite_eq_right l]

theorem surface {z : W} (p : on z) :
    ∃ a, square z a ∧ Continuous (tile z a) ∧
      Function.LeftInverse (view (spare z)) (tile z a) := by
  obtain ⟨a,h,t⟩ := (entire true z).mpr p
  have v := (swap_vertices true z a).mpr h
  have e := (projected true z a).trans (lit h t).1
  exact ⟨_,present v e ((above _ _ le_rfl).trans t),continuous_tile _ _,screen _ _⟩

end
end KnotRoundTrip.Next.Spot
