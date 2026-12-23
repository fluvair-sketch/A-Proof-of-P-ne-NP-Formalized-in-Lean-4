import FeasibleSpace
import Mathlib.Topology.Ultrafilter

/-! The closure of the printed points over any language. A continuous
Boolean reader on the feasible compactification is exactly a P test,
even if the continuous function is given with no complexity bound. -/
namespace KnotRoundTrip.Next.Feasible
open Complexity BarrierRoundTrip Filter Topology
open Stars (W)
open scoped Classical
noncomputable section

def front (D : Language) := {p | ∃ u : Ultrafilter W, point u=p ∧ D∈u}

theorem tends (u : Ultrafilter W) :
    Tendsto printed (u : Filter W) (𝓝 (point u)) := by
  rw [tendsto_pi_nhds]
  intro T
  suffices h : ∀ᶠ x in (u : Filter W), point u T=printed x T from tendsto_const_nhds.congr' h
  by_cases a : T.val∈u
  · exact (show ∀ᶠ x in (u : Filter W), x∈T.val from a).mono
      fun x h => decide_eq_decide.mpr (iff_of_true a h)
  exact (show ∀ᶠ x in (u : Filter W), x∉T.val from Ultrafilter.compl_mem_iff_notMem.mpr a).mono
    fun x h => decide_eq_decide.mpr (iff_of_false a h)

theorem compact (D : Language) : IsCompact (front D) := by
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro v inside
  have lift (p : Point) : ∃ u : Ultrafilter W, p∈front D → point u=p ∧ D∈u := by
    by_cases a : p∈front D
    · obtain ⟨u,t⟩ := a;exact ⟨u,fun _ => t⟩
    exact ⟨pure [],fun h => (a h).elim⟩
  choose f chooseF using lift
  let u := v.bind f
  have on : ∀ᶠ p in (v : Filter Point), p∈front D := inside
  have t : D∈u := by
    change ∀ᶠ p in (v : Filter Point), D∈f p
    exact on.mono fun p h => (chooseF p h).2
  refine ⟨point u,⟨_,rfl,t⟩,?_⟩
  suffices g : Tendsto id (v : Filter Point) (𝓝 (point u)) by
    rwa [Filter.Tendsto,Filter.map_id] at g
  rw [tendsto_pi_nhds]
  intro T
  have m : {p : Point | T.val∈f p}∈v ↔ T.val∈u := Iff.rfl
  suffices h : ∀ᶠ p in (v : Filter Point), point u T=p T from tendsto_const_nhds.congr' h
  by_cases e : T.val∈u
  · have a : ∀ᶠ p in (v : Filter Point), T.val∈f p := m.mpr e
    exact (on.and a).mono fun p h => (decide_eq_decide.mpr (iff_of_true e h.2)).trans
      (congrFun (chooseF p h.1).1 T)
  have a : ∀ᶠ p in (v : Filter Point), T.val∉f p :=
    Ultrafilter.compl_mem_iff_notMem.mpr (mt m.mp e)
  exact (on.and a).mono fun p h => (decide_eq_decide.mpr (iff_of_false e h.2)).trans
    (congrFun (chooseF p h.1).1 T)

theorem closure (D : Language) : _root_.closure (printed '' D)=front D := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (compact D).isClosed
    rintro _ ⟨x,t,rfl⟩
    exact ⟨pure x,by funext T;exact decide_eq_decide.mpr Iff.rfl,t⟩
  rintro _ ⟨u,rfl,p⟩
  apply mem_closure_of_tendsto (tends u)
  exact (show ∀ᶠ x in (u : Filter W), x∈D from p).mono fun x h => ⟨_,h,rfl⟩

theorem boundary (D : Language) (p : Point) :
    ambiguous D p ↔ p∈front D ∩ front Dᶜ := by
  constructor
  · rintro ⟨u,v,a,b,l,r⟩;exact ⟨⟨u,a,l⟩,⟨v,b,Ultrafilter.compl_mem_iff_notMem.mpr r⟩⟩
  rintro ⟨⟨u,a,l⟩,v,b,r⟩;exact ⟨u,v,a,b,l,Ultrafilter.compl_mem_iff_notMem.mp r⟩

theorem readers (D : Language) :
    (∃ f : Point → Bool, Continuous f ∧ (∀ x, f (printed x)=true ↔ x∈D)) ↔ D∈P := by
  refine ⟨?_,fun h => ⟨fun p => p ⟨D,h⟩,continuous_apply _,fun _ => decide_eq_true_iff⟩⟩
  rintro ⟨f,c,t⟩
  by_contra absent
  obtain ⟨⟨p,b⟩⟩ := (blocked _).mpr absent
  obtain ⟨a,d⟩ := (boundary _ _).mp b
  have yes : front D ⊆ {p | f p=true} := by
    rw [←closure]
    apply closure_minimal _ (isClosed_eq c continuous_const)
    rintro _ ⟨x,e,rfl⟩;exact (t x).mpr e
  have no : front Dᶜ ⊆ {p | f p=false} := by
    rw [←closure]
    apply closure_minimal _ (isClosed_eq c continuous_const)
    rintro _ ⟨x,e,rfl⟩;exact Bool.eq_false_iff.mpr (mt (t x).mp e)
  exact Bool.false_ne_true ((show f p=false from no d).symm.trans (yes a))

end
end KnotRoundTrip.Next.Feasible
