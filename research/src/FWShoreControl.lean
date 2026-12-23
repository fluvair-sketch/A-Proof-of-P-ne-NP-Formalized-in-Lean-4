import FWSubstitute
import FWShoreFoil
import FWEndgame

/-! The extra columns can all be present on a negative native packet.
    Bind the comparison table to the same reduction, same code, same
    public gate and the same minimum-price replay. The control machine
    is explicitly NOT a correct decider. -/
namespace FinalWeave.ShoreControl
open Complexity KnotRoundTrip.Next PNP.Replay
open CoastlineQ.Own.Cube.OriginCut
open Pairs (Input)
open Press (SourceTest middle firstP firstNP)
open Retest (Point)
open scoped Classical
noncomputable section

abbrev W := List Bool
variable {E : ℕ} {p : W} {R g : W → W}

def live (P : Pairs p E) (e : Input E ≃ Slot E) (R : W → W) (c : W)
    (S : Finset (Slot E)) (i j : Slot E) :=
  let z := R (Complexity.pair p c)
  let r := Press.queryWord P (e.symm i) (e.symm j)
  if i∈S then firstP (middle P z) r else firstNP (middle P z) r

def actual (P : Pairs p E) (e : Input E ≃ Slot E) (R : W → W) (c : W)
    (S : Finset (Slot E)) : Square E :=
  Matrix.of fun i j => if live P e R c S i j then 1 else 0

def panel (P : Pairs p E) (e : Input E ≃ Slot E) (R : W → W) (c : W)
    (S : Finset (Slot E)) (a : Point ↪ Slot E) : Kernel.Panel :=
  fun i j => decide (∃ t, live P e R c S (a i) (a t) ∧ t≠j)

theorem same (P : Pairs p E) (e : Input E ≃ Slot E)
    (test : SourceTest R) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (c : W) (price : c.length ≤ p.length^3) (S : Finset (Slot E)) (i j : Slot E) :
    live P e R c S i j ↔ Retest.ask e S i j=false := by
  have sat : R (Complexity.pair p c) ∈ SAT.language := by
    apply (Press.source_iff test valid).mpr
    exact fun full => no ((Shore.original _).mpr ⟨valid,c,price,full.2⟩)
  obtain ⟨l,r,_⟩ := Press.crossed P (R (Complexity.pair p c)) (e.symm i) (e.symm j)
  rw [Retest.cell,Press.Plain.cell]
  unfold live
  by_cases h : i∈S <;> simp [h,l,r,sat]

def Surface (g R : W → W) (p : W) (E : ℕ) :=
  ∃ (P : Pairs p E) (e : Input E ≃ Slot E) (a : Point ↪ Slot E) (k : Point),
    (∀ i j : Input E, let x := Press.Shared.Binary.code i j
     BarrierRoundTrip.Plain.price x (g x) (Uniform.reader x)=1) ∧
    ∀ c : W, c.length ≤ p.length^3 →
      (∀ i j, i≠j → Substitute.alternate P e.symm a R c i j) ∧
      (∀ S, actual P e R c S=Retest.table e S ∧ panel P e R c S a=Retest.face e S a) ∧
      panel P e R c {a k} a = Kernel.overlay (panel P e R c ∅ a) (Kernel.pulse (k,k)) ∧
      SecondExchange.total K15Code.f (panel P e R c ∅ a)=1 ∧
      SecondExchange.total K15Code.f (panel P e R c {a k} a)≠1 ∧
      ∀ q, 4*E≤q → ∃ u : Book E, u.run.Zhat-u.run.F=actual P e R c {a k} ∧
        Accurate u q ∧ u.total q=q*2^E ∧
        ∀ b, b<E → ∀ tag : Input E → Input b, ¬Mask.preserves u tag e Uniform.reader

theorem surface (built : ∀ x, BarrierRoundTrip.Thread.Built x (g x))
    (test : SourceTest R) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (wide : 3≤E) (P : Pairs p E) : Surface g R p E := by
  let e := Mask.enumeration E
  obtain ⟨a⟩ := Press.Plain.at_scale E wide
  let k := Weave.OddCube.origin
  obtain ⟨_,_,one,turn,first,last,all⟩ := Retest.single_program built wide e a k
  refine ⟨P,e,a,k,one,fun c price => ?_⟩
  have law := same P e test valid no c price
  have table (S) : actual P e R c S = Retest.table e S := by
    ext i j
    simp only [actual,Retest.table,Matrix.of_apply,law]
  have face (S) : panel P e R c S a = Retest.face e S a := by
    funext i j
    simp only [panel,Retest.face,law]
  rw [face {a k},face ∅,table {a k}]
  refine ⟨fun i j ne => ?_,fun S => ⟨table S,face S⟩,turn,first,last,fun q bits => ?_⟩
  · exact (Substitute.meaning P e.symm a test valid e.symm.injective i j ne).mpr
      (fun full => no ((Shore.original _).mpr ⟨valid,c,price,full.2⟩))
  obtain ⟨u,r,ok,fee,_,missing⟩ := all q bits
  exact ⟨u,r,ok,fee,missing⟩

theorem example_family :
    ∃ g ∈ FP, (∀ x, BarrierRoundTrip.Thread.Built x (g x)) ∧
      Endgame.Ready g Uniform.reader ∧ ∃ R∈FP, SourceTest R ∧
      ∀ E≥3, ∃ H, ∀ l≥H,
        let A := Feedback.Native.Example.source
        let p := Shore.page A l
        p∈Shore.dom ∧ p∉Shore.Q ∧ ¬Shore.real A l ∧ Surface g R p E := by
  obtain ⟨g,fp,built⟩ := BarrierRoundTrip.Thread.build
  obtain ⟨R,fast,test,_⟩ := Press.reduce
  refine ⟨g,fp,built,(Endgame.pinned_escape built).1,R,fast,test,fun E wide => ?_⟩
  obtain ⟨H,data⟩ := ShoreFoil.cofinal E
  refine ⟨H,fun l h => ?_⟩
  obtain ⟨valid,no,wrong,⟨P⟩⟩ := data l h
  exact ⟨valid,no,wrong,surface built test valid no wide P⟩

end
end FinalWeave.ShoreControl
#print axioms FinalWeave.ShoreControl.surface
#print axioms FinalWeave.ShoreControl.example_family
