import FenceGap
import SeamResult

/-! The entire solution space and the real zero fiber react to a
mismatch in the SAME way. This uses the actual homotopy equivalences
and the intermediate value theorem, not a Betti-number heuristic. -/
namespace KnotRoundTrip.Next.Fence
open Flags (Graph)
open Chambers.Geo (Space cube)
open Complexity BarrierRoundTrip
open Stars (W)
open Finset
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {m i j k : ℕ} {u v : Data} {G : Graph}

open Spot.Free (board)
open Flags (simplex)
open Seam (space fibre)

theorem two_values {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → ℝ) (c : Continuous f) (p : ∀ x, f x=0 ∨ f x=1) (x y : X) : f x=f y := by
  have n (a b : X) (l : f a=0) (h : f b=1) : False := by
    have t : (1/2:ℝ)∈Set.Icc (f a) (f b) := by rw [l,h];norm_num
    obtain ⟨z,v⟩ := intermediate_value_univ a b c t
    rcases p z with q|q <;> linarith
  rcases p x with a|a <;> rcases p y with b|b
  · exact a.trans b.symm
  · exact (n _ _ a b).elim
  · exact (n _ _ b a).elim
  exact a.trans b.symm

theorem inherits {s : Set Space} (e : ↥s ≃ₕ ↥(simplex G)) (l : 1<G.size) (h : isolated G) :
    ¬IsPreconnected s := by
  intro t
  haveI : PreconnectedSpace ↥s := isPreconnected_iff_preconnectedSpace.mp t
  let f := fun y : ↥(simplex G) => y.val 0
  have c : Continuous f := (continuous_apply _).comp continuous_subtype_val
  have v (y) : f y=0 ∨ f y=1 := discrete h y.2
  have r (y : ↥(simplex G)) : f (e (e.invFun y))=f y := by
    obtain ⟨H⟩ := e.right_inv
    have d := two_values (f ∘ H.evalAt y) (c.comp (H.evalAt y).continuous) (fun _ => v _) 0 1
    rw [Function.comp_apply,Function.comp_apply,_root_.Path.source,_root_.Path.target] at d
    exact d
  let a : ↥(simplex G) := ⟨_,inside G.pos⟩
  let b : ↥(simplex G) := ⟨_,inside l⟩
  have m := two_values (f ∘ e) (c.comp e.continuous) (fun _ => v _) (e.invFun a) (e.invFun b)
  have w : f a=f b := (r a).symm.trans (m.trans (r b))
  exact one_ne_zero (α:=ℝ) w

theorem criterion {s : Set Space} (h : 0<m)
    (p : Nonempty (↥s ≃ₕ ↥(simplex (graph m u v)))) :
    (¬IsPreconnected s ↔ same m u v) ∧ (ContractibleSpace ↥s ↔ ¬same m u v) := by
  obtain ⟨e⟩ := p
  have a (t : same m u v) := inherits e (by change 1<4*m+1;omega) (blocked t)
  have b (t : ¬same m u v) := e.contractibleSpace_iff.mpr (contract t)
  have k (q : ContractibleSpace ↥s) : IsPreconnected s :=
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  exact ⟨⟨fun t => Classical.byContradiction (fun h => t (k (b h))),a⟩,
    ⟨fun t m => a m (k t),b⟩⟩

theorem comparison (w : W) (h : 0<m) (u v : Data) :
    let G := graph m u v
    (¬IsPreconnected (space G false w) ↔ same m u v) ∧
    (¬IsPreconnected (fibre G false w 0) ↔ chi G≠1) ∧
    (ContractibleSpace ↥(space G false w) ↔ ¬same m u v) ∧
    ContractibleSpace ↥(space G true w) ∧
    ∀ y∈cube (Elevator.Middle.expand (board w)), ∀ d, (d=true ∨ y≠0) →
      ContractibleSpace ↥(fibre G d w y) := by
  obtain ⟨l,t,r,b⟩ := Seam.topology (graph m u v) w
  exact ⟨(criterion h l).1,(criterion h r).1.trans (test h u v).symm,(criterion h l).2,t,b⟩

end
end KnotRoundTrip.Next.Fence
