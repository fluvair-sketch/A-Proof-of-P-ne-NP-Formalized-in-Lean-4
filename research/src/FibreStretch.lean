import FibreGrade

/-! First move only the data coordinates. Both marked controls
and all auxiliary variables keep their old values. Any fixed
endpoint remains fixed. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

namespace Top
variable {x y w : Lit} {d e : Bool} {k : ℕ}

def stretch (z : Bits) (p : Space) : Space :=
  fun i => if addr z 6 ≤ i ∧ i<addr z (base z) then fit (p i) else p i

theorem stretch_c (z : Bits) : Continuous (stretch z) := by
  apply continuous_pi
  intro i
  by_cases e : addr z 6 ≤ i ∧ i<addr z (base z)
  · simp only [stretch,ite_eq_left e];exact fit_c.comp (continuous_apply _)
  simp only [stretch,ite_eq_right e];exact continuous_apply _

theorem stable (z : Bits) (h : hits p i b) : stretch z p i=p i := by
  rw [stretch];split
  · exact fixes (b:=b) h
  rfl
theorem inherit_corners (g : between p (stretch z p) q) (h : corner q a) : corner p a := by
  intro i
  exact ⟨fun e => (h i).1 ((g i (stable z (b:=false) e).symm).trans e),
    fun e => (h i).2 ((g i (stable z (b:=true) e).symm).trans e)⟩

theorem stretches (h : p∈full z peak) (t : I) : line p (stretch z p) t∈full z peak := by
  have v : Chambers.Geo.unit (stretch z p) := by
    intro i
    rw [stretch];split
    · exact Flags.bounded _
    exact h.1 i
  obtain ⟨a,b⟩ := along h.1 v t
  exact ⟨a,fun _ g => h.2 _ (inherit_corners b g)⟩

theorem safe (h : p∈full z peak) : stretch z p∈full z peak :=
  (_root_.Path.target _ : line p (stretch z p) 1=stretch z p) ▸ stretches h 1

theorem before (h : x.var+6<base z) (p : Space) :
    stretch z p (raw z x)=fit (p (raw z x)) := by
  rw [stretch,ite_eq_left (by unfold raw addr;omega)]
theorem frozen (z : Bits) (p : Space) (i : ℕ) :
    stretch z p (aux z i)=p (aux z i) ∧ stretch z p (aux z i+1)=p (aux z i+1) := by
  constructor <;> rw [stretch,ite_eq_right (by unfold aux addr;omega)]

theorem bounds (k : (task z)[i]?=some [x,y,w]) :
    x.var+6<base z ∧ y.var+6<base z ∧ w.var+6<base z := by
  have g := Overall.Cap.large (task z) _ (List.mem_of_getElem? k)
  exact ⟨g x (by simp),g y (by simp),g w (by simp)⟩

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
