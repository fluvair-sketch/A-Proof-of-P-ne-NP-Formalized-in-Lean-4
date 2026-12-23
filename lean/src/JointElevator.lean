import JointFamilies

/-! A precise form of the elevator question. Arbitrarily many
*fixed* Boolean readers, unrestricted in their access pattern, do
agree simultaneously on two public boards under the product bound.
Both ordinary answers are positive. The differing printed bit can
nevertheless be accessed, and a common P test separates the family. -/
namespace KnotRoundTrip.Next.JointObservation
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.Observation (AgreeOn HasCommonBoundary)
open Spot.Ordered (shrinks)
open scoped Classical
noncomputable section

def bit (i : ℕ) : Language := {x | Assignment.get x i=true}

theorem bit_P (i : ℕ) : bit i∈P :=
  FPPred.mem_P (FPPred.getBit id_mem_FP (UnaryFn.const i))

theorem index {x y : W} (s : x.length=y.length) (h : x≠y) :
    ∃ j<x.length, ¬(x∈bit j ↔ y∈bit j) := by
  by_contra! u
  apply h
  refine List.ext_getElem s ?_
  intro i l r
  have p := u i l
  apply Bool.eq_iff_iff.mpr
  simpa [bit,Assignment.get,l,r] using p

def supported (z : W) := Elevator.Middle.asks z ∧
  ThreeSAT.Witness (Elevator.Middle.rightBoard z) [] ∧
  ThreeSAT.Witness (Spot.emit true z) [] ∧
  (∀ d, ThreeSAT.Witness (Spot.Ordered.code d z) (Spot.Ordered.give d z []))

theorem honest (x : W) : supported (NameSwap.panel x) := by
  obtain ⟨p,q⟩ := Spot.positive true x
  exact ⟨NameSwap.panel_yes _,p,q,fun d => (Spot.Ordered.right d p).1⟩

theorem alternative (B : Finset ↥(observed (primary true))) :
    ∃ n, ∀ k≥n, ∃ x y : W, x.length=Dense.boardSize k ∧ x.length=y.length ∧
      supported x ∧ supported y ∧ AgreeOn B x y ∧
      ¬shrinks false x ∧ shrinks false y ∧ shrinks true x ∧ shrinks true y ∧
      (∃! p, Spot.Ordered.bad x p) ∧ (¬∃ p, Spot.Ordered.bad y p) ∧
      x∈Dense.language ∧ y∉Dense.language ∧
      (∃ j<x.length, bit j∈P ∧ ¬(x∈bit j ↔ y∈bit j)) := by
  obtain ⟨n,h⟩ := finite (primary true) B
  refine ⟨n,fun k ge => ?_⟩
  obtain ⟨a,b,ne,s,t,agree,_,_⟩ := h k ge
  let x := Dense.input (k:=k) a b
  let y := Dense.input (k:=k) a a
  have ex : Spot.on x := (Spot.unique true x).mp s
  have ey : ¬Spot.on y := mt (Spot.unique true y).mpr t
  have lx : x.length=Dense.boardSize k := Dense.length a b
  have ly : x.length=y.length := lx.trans (Dense.length a a).symm
  have px : x∈Dense.language := (Dense.same true a b).mpr s
  have py : y∉Dense.language := mt (Dense.same true a a).mp t
  obtain ⟨j,r,w⟩ := index ly (fun e => py (e ▸ px))
  have u := Spot.Ordered.deformation x
  have v := Spot.Ordered.deformation y
  exact ⟨x,y,lx,ly,honest _,honest _,agree,fun a => u.1.mp a ex,v.1.mpr ey,u.2,v.2,
    ⟨0,(Spot.Ordered.classify _ _).mpr ⟨rfl,ex⟩,
      fun _ p => ((Spot.Ordered.classify _ _).mp p).1⟩,
    fun ⟨_,p⟩ => ey ((Spot.Ordered.classify _ _).mp p).2,px,py,_,r,bit_P _,w⟩

theorem limit :
    HasCommonBoundary (light slow) Spot.Ordered.obstruction ∧
    (HasCommonBoundary P Spot.Ordered.obstruction ↔ PNP.ArithmeticTransfer.SourceTransfer) ∧
    (¬HasCommonBoundary (observed (primary true) ∪ {Dense.language})
      Spot.Ordered.obstruction) ∧ Dense.language∈P := by
  have v := Spot.Ordered.complete_problem
  have a := v.2.2.symm
  have h := lifted true
  rw [←PNP.Projection.boundary_iff] at a
  refine ⟨?_,a,?_,Dense.public_test⟩
  · rw [v.1];exact h.1
  rw [v.1];exact h.2.2.2.2.2.2.2.2.1

end
end KnotRoundTrip.Next.JointObservation
