import OwnCubeOriginLaw

/-! One scale of the original synthesis and its exact kernel,
plus an optional larger tensor on the same page. The larger
matrix is used only for the information bound. The original
scale is retained for the arithmetic comparison. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open PNP.Replay (Slot)
open PNP.Weaving (Supply)
open Bundle (stride Process Record)
open Pairs (Input)
open Weave.OddCube (Corner)
open Port (Board Dialogue)
variable {p : Bits} {n C α : ℕ}

theorem also_large (rates : Rates p C n) (pos : 0<C) (high : 200*C≤p.length)
    (small : α≤p.length) : α+3*stride p≤n/2-stride p := by
  have cube : p.length≤p.length^3 := Nat.le_self_pow (by decide) _
  have lo : α+3*stride p≤8*p.length^3 := by unfold stride;omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<20*C by positivity)
  calc
    _ ≤ 20*C*(8*p.length^3) := Nat.mul_le_mul_left _ lo
    _ = 160*C*p.length^3 := by ring
    _ ≤ p.length^3*p.length^3 := Nat.mul_le_mul_right _ (by omega)
    _ = p.length^6 := by ring
    _ ≤ _ := rates.states

def Identified (a : Supply) (m : Machines) (p : Bits) (T V : Finset Bits) (C u : ℕ) :=
  ∃ P : Pairs p (dimension p), Agreement m p T V C P ∧
    (∀ b, (Query.OneAtATime P (Query.pick m.F) b ↔ 1≤b) ∧
      (Query.Joint P (Query.pick m.F) b ↔ dimension p≤b)) ∧
    (∀ x i, Feedback.Native.defend m.R.fn p (Query.result P x i (Query.pick m.F))=
      P.row i (!(IndexSAT.reply a P x (IndexSAT.probe i)))) ∧
    (∃ f : Slot (3*u) → Input (dimension p), IndexSAT.Law a P m.D.fn T f) ∧
    ∃ h : Slot (3*stride p) → Input (dimension p), IndexSAT.Law a P m.D.fn T h ∧
      ∀ extra : Slot (3*stride p) → Bits, (∀ i, (extra i).length≤p.length^3) →
        ¬IndexSAT.Continue a P h extra

theorem identify_all (a : Supply) {m : Machines} {V T : Finset Bits}
    {P : Pairs p (dimension p)} (data : Agreement m p T V C P)
    (valid : p∈Shore.dom) (core : Core p T)
    {A : List (List ℕ)}
    (legal : ∀ u v, PNP.TriangleSimulation.signature a.reader.level (pair u v)∈A)
    {u : ℕ} (pos : 0<C) (high : 200*C≤p.length)
    (letters : A.toFinset.card≤u) (depth : u≤p.length) (go : 0<u) :
    Identified a m p T V C u := by
  have old := IndexSAT.room_bound data.scale pos (by omega) letters depth
  have enough := also_large data.scale pos high (letters.trans depth)
  have next : 0<stride p := by unfold stride;omega
  refine ⟨P,data,Query.order P valid core m.allCases (by have := data.scale.many;omega),
    fun x i => IndexSAT.samebit P x i a valid (Drop.negative core) data.algorithm.2 m.check,
    IndexSAT.build a core m.chooses P data.scale legal go old,?_⟩
  obtain ⟨h,both⟩ := IndexSAT.build a core m.chooses P data.scale legal next enough
  exact ⟨h,both,fun _ fee => IndexSAT.no_extra both.family (by omega) fee⟩

set_option maxHeartbeats 2200000 in
theorem endpoint (a : Supply) :
    ∃ (m : Machines) (q : Process m) (G : Bits → Bits) (K C N : ℕ),
      Weave.Programs m G ∧ 0<K ∧ 0<C ∧ ∀ u≥N,
      ∃ (x : Qualified m.A) (b : Board (3*u)) (y : Bits) (n : ℕ)
        (T : Finset Bits) (s : Record q m.A x.val b) (e : Corner ↪ Slot (3*u))
        (d : Dialogue Bool (2^(3*u)-1) 0),
        Plate.Aligned a m q G K u x b y n T s e d ∧ Integrated m q G C u x b n T s e ∧
        Identified a m (Shore.page m.A x.val) T (visible b e) C u := by
  obtain ⟨m,q,G,K,D,N,programs,k,pos,all⟩ := together a
  obtain ⟨A,legal⟩ := a.finite
  refine ⟨m,q,G,K,D,max N (max A.toFinset.card (200*D)),programs,k,pos,fun u limit => ?_⟩
  obtain ⟨x,b,y,n,T,s,e,d,aligned,link⟩ := all u (by omega)
  have rise : u≤(Shore.page m.A x.val).length := by
    rw [←aligned.stage.packet,aligned.stage.data.size]
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ m.pos)
  refine ⟨x,b,y,n,T,s,e,d,aligned,link,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,P,data⟩ := link
  exact identify_all a data (NativeSafety.uniformCompactDomain_own _ _)
    aligned.stage.trail.final.core legal pos (by omega) (by omega) rise (by omega)

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.also_large
#print axioms CoastlineQ.Own.Cube.OriginCut.identify_all
#print axioms CoastlineQ.Own.Cube.OriginCut.endpoint
