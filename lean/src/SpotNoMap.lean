import SpotFlat

/-! The inverse witness translation really is a uniform, reversible
bit operation. It cannot extend to a continuous map on the exceptional
real fiber, even if its intermediate images may leave that fiber. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (vertex zero)
open Chambers.Geo (Space cube draw)
open scoped Classical
noncomputable section

variable {s : Bool} {z : W}

theorem no_bridge {S : Set Space} (m : S ⊆ cube (form s z))
    {p q : Space} (l : p∈S) (r : q∈S) (e : p 2=0) (h : q 2=1) :
    ¬IsPreconnected S := by
  intro t
  have f : Continuous (fun v : Space => v 2) := continuous_apply 2
  have mid : (1/2:ℝ)∈Set.Icc (p 2) (q 2) := by rw [e,h];norm_num
  obtain ⟨w,b,c⟩ := t.intermediate_value l r f.continuousOn mid
  change w 2=1/2 at c
  have v := discrete (m b)
  rw [c] at v;norm_num at v

def extendsCode (s : Bool) (z : W) (F : Space → Space) :=
  ContinuousOn F (flat z 0) ∧ Set.MapsTo F (flat z 0) (cube (form s z)) ∧
  ∀ a, vertex (plain z) a → project z a=zero → F (draw a)=draw (toggle s a)

theorem flat_release (s : Bool) {a : TotalAssignment} (v : vertex (form s z) a)
    (p : project z a=zero) : draw (toggle s a)∈flat z 0 :=
  ⟨Chambers.Geo.include_vertex ((swap_vertices s z a).mpr v),
    by rw [vertices,projected,p,bottom]⟩

theorem no_extension (s : Bool) (e : on z) : ¬∃ F, extendsCode s z F := by
  rintro ⟨F,c,m,h⟩
  have u : (0:Space)∈cube (expand z) := bottom ▸ Chambers.Geo.include_vertex e.2
  have pre := (trivial u).isConnected.2.image F c
  have range : F '' flat z 0 ⊆ cube (form s z) := by
    rintro _ ⟨p,v,rfl⟩;exact m v
  have included (a : TotalAssignment) (p : vertex (form s z) a) (v : project z a=zero) :
      draw a∈F '' flat z 0 := by
    refine ⟨_,flat_release s p v,?_⟩
    rw [h _ ((swap_vertices _ _ _).mpr p) ((projected _ _ _).trans v),(invert s) a]
  obtain ⟨a,p,b⟩ := (entire s z).mpr e
  obtain ⟨v,t⟩ := written s e.2
  exact no_bridge range (included _ v t) (included _ p (lit p b).1)
    (by simp [draw,clean]) (by simp [draw,b]) pre

theorem no_onto (s : Bool) (e : on z) :
    ¬∃ F : Space → Space, ContinuousOn F (flat z 0) ∧ F '' flat z 0=fiber s z 0 := by
  rintro ⟨F,c,u⟩
  have base : (0:Space)∈cube (expand z) := bottom ▸ Chambers.Geo.include_vertex e.2
  exact apart s e (u ▸ (trivial base).isConnected.2.image F c)

theorem obstruction (s : Bool) (x : W) (h : x∈SAT.language) :
    let z := NameSwap.panel x
    (∃! y, exceptional s z y) ∧
    (∀ y∈cube (expand z), IsPathConnected (flat z y)) ∧
    ¬∃ F, extendsCode s z F := by
  intro z
  exact ⟨(active s x).mpr h,fun _ v => trivial v,no_extension s ((panel_on x).mpr h)⟩

end
end KnotRoundTrip.Next.Spot
