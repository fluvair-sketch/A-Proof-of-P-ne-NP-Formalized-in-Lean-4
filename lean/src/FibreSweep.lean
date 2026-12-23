import FibreModel

/-! A simultaneous coordinate replacement is legal whenever
every partial replacement preserves the vertex conditions. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start challenge)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F G : X → Space}
open Seam (travel)

theorem partial_lift (m : between p (paint U a p) q) (c : corner q u) :
    ∃ v V, corner p v ∧ V⊆U ∧ stamp V a v=u := by
  let W := {i | i∈U ∧ u i=a i}
  let v := fun i => if i∈W then pick p i else u i
  have t : corner p v := by
    intro i
    by_cases e : i∈W
    · simpa only [v,ite_eq_left e] using round p i
    rw [show v i=u i from ite_eq_right e]
    rcases Subdivision.inherit_bit m c i with ⟨w,h,y⟩|⟨w,h,y⟩
    · rw [y];exact h i
    by_cases g : i∈U
    · exact (e ⟨g,y.trans (agree h i (ite_eq_left g))⟩).elim
    rw [y];simpa only [paint,ite_eq_right g] using h i
  refine ⟨v,W,t,fun _ h => h.1,?_⟩
  funext i
  by_cases h : i∈W
  · exact (ite_eq_left h).trans h.2.symm
  simp only [stamp,v,ite_eq_right h]

theorem painted (c : Continuous F) (h : ∀ x, F x∈space A)
    (ok : ∀ v, A v → ∀ V⊆U, A (stamp V a v)) :
    travel (space A) F (paint U a ∘ F) := by
  refine ⟨fun t => line (F t.2) (paint U a (F t.2)) t.1,
    Flags.line_c (c.comp continuous_snd) (((continuous_paint _ _).comp c).comp continuous_snd)
      continuous_fst,?_,fun _ => _root_.Path.source _,fun _ => _root_.Path.target _⟩
  rintro ⟨t,x⟩
  have v : Chambers.Geo.unit (paint U a (F x)) := by
    intro i
    rw [paint];split
    · exact by simp [draw];split <;> simp
    exact (h x).1 i
  obtain ⟨l,k⟩ := along (h x).1 v t
  refine ⟨l,fun u e => ?_⟩
  obtain ⟨v,V,p,q,rfl⟩ := partial_lift k e
  exact ok _ ((h x).2 _ p) _ q

theorem arrival (g : p∈space A) (h : ∀ v, A v → B (stamp U a v)) :
    paint U a p∈space B := by
  constructor
  · intro i
    rw [paint];split
    · exact by simp [draw];split <;> simp
    exact g.1 i
  intro u e
  obtain ⟨v,t,rfl⟩ := lift_corner e
  exact h _ (g.2 _ t)

theorem plane (l : ∀ v, A v → B v) :
    space A⊆space B := fun _ h => ⟨h.1,fun a t => l _ (h.2 a t)⟩

theorem narrowed (h : travel (space A) F G) (l : ∀ v, A v → B v) :
    travel (space B) F G := by
  obtain ⟨H,c,v,k,r⟩ := h
  exact ⟨H,c,fun u => plane l (v u),k,r⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
