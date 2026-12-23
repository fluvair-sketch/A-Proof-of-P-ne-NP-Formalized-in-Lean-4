import SpotCost
import KnotBraid

/-! Two paths starting in opposite components of the exceptional
fiber. Project to the real switch coordinate and *any* other
coordinate. The order along the switch cannot change. With matching
endpoints the projected braid contracts relative to both ends in
the ambient configuration space; no assertion of a contraction
inside the solution complex is used. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers.Geo (Space cube)
open unitInterval
open scoped Classical
noncomputable section

abbrev Strand := I → Space
def inside (s : Bool) (z : W) (p : Strand) :=
  Continuous p ∧ ∀ t, p t∈cube (form s z)
def view (j : ℕ) (p : Space) : ℝ × ℝ := (p 2,p j)
def trace (j : ℕ) (p q : Strand) (t : I) := (view j (p t),view j (q t))
def apartAt (v : (ℝ × ℝ) × (ℝ × ℝ)) := v.1≠v.2
def contracts (j : ℕ) (p q : Strand) :=
  ∃ H : I × I → (ℝ × ℝ) × (ℝ × ℝ), Continuous H ∧
    (∀ t, H (0,t)=trace j p q t) ∧
    (∀ t, H (1,t)=trace j p q 0) ∧
    (∀ u, H (u,0)=trace j p q 0 ∧ H (u,1)=trace j p q 0) ∧
    ∀ u t, apartAt (H (u,t))

variable {s : Bool} {z : W} {p q : Strand}

theorem constant_layer (h : inside s z p) (t : I) : p t 2=p 0 2 := by
  have m : Set.range p ⊆ cube (form s z) := by
    rintro _ ⟨a,rfl⟩;exact h.2 a
  have pre := isPreconnected_range h.1
  have u : p 0∈Set.range p := ⟨_,rfl⟩
  have v : p t∈Set.range p := ⟨_,rfl⟩
  rcases discrete (h.2 t) with a|a <;> rcases discrete (h.2 0) with b|b
  · exact a.trans b.symm
  · exact (no_bridge m v u a b pre).elim
  · exact (no_bridge m u v b a pre).elim
  exact a.trans b.symm

def squash (p : Strand) (u : I × I) : Space :=
  fun i => (1-(u.1:ℝ))*p u.2 i+(u.1:ℝ)*p 0 i

theorem project_cont (j : ℕ) (p : Strand) (c : Continuous p) :
    Continuous (fun u => view j (squash p u)) := by
  have each (i : ℕ) : Continuous (fun u => squash p u i) := by
    have f : Continuous (fun u : I × I => p u.2 i) :=
      (continuous_apply i : Continuous (fun v : Space => v i)).comp (c.comp continuous_snd)
    have g : Continuous (fun u : I × I => (u.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub g).mul f).add (g.mul continuous_const)
  exact (each _).prodMk (each _)

theorem layer (h : inside s z p) (u : I × I) : squash p u 2=p 0 2 := by
  rw [squash,constant_layer h];ring

theorem ambient (u : inside s z p) (v : inside s z q) (a : p 0 2=0) (b : q 0 2=1)
    (closeP : p 1=p 0) (closeQ : q 1=q 0) (j : ℕ) : contracts j p q := by
  refine ⟨fun w => (view j (squash p w),view j (squash q w)),
    (project_cont j p u.1).prodMk (project_cont j q v.1),?_,?_,?_,?_⟩
  · intro t;simp [view,squash,trace]
  · intro t;simp [view,squash,trace]
  · have e (r : Strand) (h : r 1=r 0) (w : I) :
        squash r (w,0)=r 0 ∧ squash r (w,1)=r 0 := by
      constructor <;> funext i <;> simp only [squash,h] <;> ring
    intro w
    simp only [trace,(e p closeP w).1,(e p closeP w).2,(e q closeQ w).1,(e q closeQ w).2,
      and_self]
  intro w t eq
  have ne : squash p (w,t) 2=squash q (w,t) 2 := congrArg Prod.fst eq
  rw [layer u,layer v,a,b] at ne
  exact zero_ne_one ne

theorem no_exchange (u : inside s z p) (a : p 0 2=0) {q : Space} (b : q 2=1) :
    p 1≠q := by
  intro h
  have e := constant_layer u 1
  rw [h,b,a] at e;exact one_ne_zero e

theorem separated (s : Bool) (h : on z) :
    ∃ a∈fiber s z 0, ∃ b∈fiber s z 0, a 2=0 ∧ b 2=1 ∧
    ∀ p q : Strand, inside s z p → inside s z q → p 0=a → q 0=b →
      p 1≠b ∧ (p 1=a → q 1=b → ∀ j, contracts j p q) := by
  have t := home s (Chambers.Geo.include_vertex h.2)
  rw [bottom] at t
  obtain ⟨b,v,w⟩ := high_point s h
  refine ⟨_,t,b,v,section_off _ _,w,?_⟩
  intro p q pu qu p0 q0
  have l := (congrFun p0 2).trans (section_off _ _)
  have r := (congrFun q0 2).trans w
  exact ⟨no_exchange pu l w,fun c d => ambient pu qu l r (c.trans p0.symm) (d.trans q0.symm)⟩

end
end KnotRoundTrip.Next.Spot
