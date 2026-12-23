import SpotSlide

/-! The exceptional fiber is unique even among all REAL points of the
public solution space. A zero branch is a section of the projection;
a high chamber cannot be reached by any continuous path in the fiber. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (width vertex zero)
open Chambers.Geo (Space corner cube pick draw)
open scoped Classical
noncomputable section
variable {s : Bool} {z : W} {p y : Space}

theorem discrete (h : p∈cube (form s z)) : p 2=0 ∨ p 2=1 := by
  by_cases e : p 2=0
  · exact .inl e
  right
  by_contra q
  let f := fun b : Bool => Function.update (pick p) 2 b
  have c (b) : corner p (f b) := by
    intro i
    by_cases u : i=2
    · subst i;exact ⟨fun t => (e t).elim,fun t => (q t).elim⟩
    simpa only [f,Function.update_of_ne u] using Chambers.Geo.round p i
  have t : Chambers.near (f false) (f true) :=
    ⟨2,fun i v => by simp only [f,Function.update_of_ne v]⟩
  have bad := constant (h.2 _ (c false)) (h.2 _ (c true)) t
  simp [f] at bad

theorem only (h : p∈fiber s z y) (u : p 2=1) : y=0 ∧ on z := by
  have ok (b : TotalAssignment) (c : corner p b) := lit (h.1.2 _ c) ((c 2).2 u)
  refine ⟨?_,(ok _ (Chambers.Geo.round p)).2⟩
  rw [←h.2]
  funext i
  by_cases l : i<n z
  · rw [proj,ite_eq_left l]
    by_contra bad
    let j := i+cut z
    let a := Function.update (pick p) j true
    have c : corner p a := by
      intro k
      by_cases q : k=j
      · subst k;exact ⟨fun e => (bad e).elim,fun _ => by simp [a]⟩
      simpa only [a,Function.update_of_ne q] using Chambers.Geo.round p k
    have eq := congrFun (ok a c).1 i
    rw [visible _ _ _ l] at eq
    simp [a,j,zero] at eq
  exact ite_eq_right l

theorem high_point (s : Bool) (e : on z) : ∃ p∈fiber s z 0, p 2=1 := by
  obtain ⟨a,v,t⟩ := (entire s z).mpr e
  exact ⟨draw a,⟨Chambers.Geo.include_vertex v,by rw [vertices,(lit v t).1,bottom]⟩,
    by simp [draw,t]⟩

theorem apart (s : Bool) (e : on z) : ¬IsPreconnected (fiber s z 0) := by
  intro h
  have l := home s (Chambers.Geo.include_vertex e.2)
  rw [bottom,at_zero] at l
  obtain ⟨q,t,u⟩ := high_point s e
  have f : Continuous (fun v : Space => v 2) := continuous_apply 2
  have mid : (1/2:ℝ)∈Set.Icc ((0:Space) 2) (q 2) := by rw [u];norm_num
  obtain ⟨w,b,c⟩ := h.intermediate_value l t f.continuousOn mid
  change w 2=1/2 at c
  have v := discrete b.1
  rw [c] at v;norm_num at v

theorem normal (s : Bool) (h : y∈cube (expand z)) (e : ¬(y=0 ∧ on z)) :
    IsPathConnected (fiber s z y) := by
  refine ⟨_,home s h,fun p v => lift_path v ((discrete v.1).resolve_right ?_)⟩
  exact fun u => e (only v u)

theorem classify (s : Bool) (h : y∈cube (expand z)) :
    (¬IsPreconnected (fiber s z y) ↔ y=0 ∧ on z) ∧
    (¬IsConnected (fiber s z y) ↔ y=0 ∧ on z) ∧
    (¬IsPathConnected (fiber s z y) ↔ y=0 ∧ on z) := by
  by_cases e : y=0 ∧ on z
  · obtain ⟨rfl,t⟩ := e
    have b := apart s t
    exact ⟨iff_of_true b ⟨rfl,t⟩,iff_of_true (fun w => b w.2) ⟨rfl,t⟩,
      iff_of_true (fun w => b w.isConnected.2) ⟨rfl,t⟩⟩
  have u := normal s h e
  exact ⟨iff_of_false (not_not.mpr u.isConnected.2) e,
    iff_of_false (not_not.mpr u.isConnected) e,iff_of_false (not_not.mpr u) e⟩

def exceptional (s : Bool) (z : W) (y : Space) :=
  y∈cube (expand z) ∧ ¬IsConnected (fiber s z y)

theorem identified (s : Bool) (z : W) (y : Space) :
    exceptional s z y ↔ y=0 ∧ on z := by
  refine ⟨fun h => (classify s h.1).2.1.mp h.2,?_⟩
  rintro ⟨rfl,t⟩
  exact ⟨bottom ▸ Chambers.Geo.include_vertex t.2,fun u => apart s t u.2⟩

theorem unique (s : Bool) (z : W) : (∃! y, exceptional s z y) ↔ on z := by
  constructor
  · rintro ⟨y,e,_⟩;exact ((identified s z y).mp e).2
  intro t
  exact ⟨0,(identified _ _ _).mpr ⟨rfl,t⟩,fun y p => ((identified _ _ _).mp p).1⟩

theorem active (s : Bool) (x : W) :
    (∃! y, exceptional s (NameSwap.panel x) y) ↔ x∈SAT.language :=
  (unique _ _).trans (panel_on _)

end
end KnotRoundTrip.Next.Spot
