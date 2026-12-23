import FWParityLive
import SelfRecognition

/-! Test the exact requested implication, including the original Back
    relation and image fold on a single board fixed before the address. -/
namespace FinalWeave.Reverse
open Complexity
open KnotRoundTrip.Next.Coast.Native (Bits)
open BarrierRoundTrip
open GateSelf OrthCore
open PNP.PrefixLanguage (Live)
open PNP.Transfer (Reader Correct)
open SelfRecognition (ask reserve Encodes)
open SolverImage (Back)
open Parity (liveRow rightBit signal cost event asField reversed single)
open scoped Classical
noncomputable section
variable {p r j z X : Bits} {A : List Bits} {g R S : Bits → Bits} {gate : Three.Gate}
    {k m : ℕ} {M : TM k} {U : ℕ → ℕ} {C : Prog m}

def Transfer (C : Prog m) (f : Bool → Bool → Bool) :=
  ∀ i, (label C).target (liveRow C.alpha i)=1 → f false (rightBit i)=true

def Return (C : Prog m) (X : Bits) :=
  Encodes C X ∧ ∀ u : Addr m, ∃ w, Back X w (reserve u) ∧
    w∈SolverImage.image X (4+m+1) ∧
    ((label C).target u=1 ↔ w∉SolverImage.image X (4+m))

theorem compiled (paid : TraceTarget.Calculated C) : ∃ X, Return C X := by
  obtain ⟨x,h⟩ := SelfRecognition.encodable paid
  exact ⟨x,h,SelfRecognition.reverse_reply h⟩

theorem one_trace : TraceTarget.Calculated single := by
  let x (i : Fin 2) : Wire (4+1) := Net.src (Fin.castAdd 1 (Fin.castAdd 2 i))
  let D : Net 1 (4+1) := .gate (x 0) (x 1) (.done (fun _ => Net.src 0))
  have val (i : Fin 2) (u : Addr 1) : Wire.eval (x i) (data u)=u.1 i := by
    simp [x,data]
  refine ⟨D,rfl,fun u => ?_⟩
  funext i
  rw [show D=Net.gate (x 0) (x 1) (.done (fun _ => Net.src 0)) from rfl,
    Net.run,Net.run,Net.src_eval,push_zero,val,val]
  rfl

theorem direct (u : Addr 1) : (label single).out u = OrthCore.base u.1 := by
  simp [single,label,readout,Wire.eval]

theorem pair_values :
    let a := liveRow single.alpha 0
    let b := liveRow single.alpha 1
    a.1=b.1 ∧ a.1= ![0,0] ∧ a.2.1= ![0,1] ∧ b.2.1= ![1,1] ∧
    (label single).out a=0 ∧ (label single).out b=0 ∧
    (label single).target a=0 ∧ (label single).target b=1 := by
  intro a b
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩ <;> simp only [label,orth,single,Fin.sum_univ_one] <;>
    decide +kernel

theorem ordinary {f : Bool → Bool → Bool} (truth : ∀ x y, f x y=(x && y)) :
    (∀ u, (label single).out u=asField f u.1) ∧ reversed single f := by
  have h (u : Addr 1) : (label single).out u=asField f u.1 := by
    rw [direct,Parity.actualBase truth]
  exact ⟨h,fun i => h (OrthCore.swap (liveRow single.alpha i))⟩

theorem incompatible {f : Bool → Bool → Bool} (truth : ∀ x y, f x y=(x && y))
    (old : reversed C f) : ¬Transfer C f := by
  obtain ⟨i,_,_,hit,_⟩ := Parity.split_live C truth old
  intro force
  have bad := force i hit
  rw [truth,Bool.false_and] at bad
  contradiction

/-- The two selected backups are both valid full witnesses before
    folding. Only the second is expelled. No solver is assumed. -/
theorem actual_pair (rev : Return single X) :
    let a := liveRow single.alpha 0
    let b := liveRow single.alpha 1
    ¬Live X (ask a) ∧ Live X (ask b) ∧
    ∃ u v, Back X u (reserve a) ∧ Back X v (reserve b) ∧
       u∈SolverImage.image X 6 ∧ v∈SolverImage.image X 6 ∧
       u∈SolverImage.image X 5 ∧ v∉SolverImage.image X 5 ∧ u≠v := by
  intro a b
  obtain ⟨_,_,_,_,_,_,zero,one⟩ := pair_values
  obtain ⟨u,U,hU,cu⟩ := rev.2 a
  obtain ⟨v,V,hV,cv⟩ := rev.2 b
  have miss : (label single).target a≠1 := zero.trans_ne zero_ne_one
  have keep : u∈SolverImage.image X 5 :=
    Classical.byContradiction (fun no => miss (cu.mpr no))
  have lost : v∉SolverImage.image X 5 := cv.mp one
  exact ⟨mt (rev.1 a).2.mp miss,(rev.1 b).2.mpr one,u,v,U,V,hU,hV,keep,lost,
    fun eq => lost (eq ▸ keep)⟩

/-- Correct prefix readers agree with the reverse target, including its
    one, on the separate invocation. The original request still accepts. -/
theorem separate (rev : Return C X) {f : Bool → Bool → Bool}
    (truth : ∀ x y, f x y=(x && y)) (old : reversed C f) :
    ∃ i j, rightBit i=rightBit j ∧ f false (rightBit i)=false ∧
      let a := liveRow C.alpha i
      let b := liveRow C.alpha j
      (label C).target a=1 ∧ (label C).target b=0 ∧
      Live X (ask a) ∧ ¬Live X (ask b) ∧
      ∀ rd : Reader, Correct rd →
        SelfRecognition.reply rd X a=1 ∧ SelfRecognition.reply rd X b=0 ∧
        ReaderGraph.atQ rd X (ask a) ≠ ReaderGraph.atQ rd X (ask b) := by
  obtain ⟨i,j,same,on,off⟩ := Parity.split_live C truth old
  let a := liveRow C.alpha i
  let b := liveRow C.alpha j
  have one : Live X (ask a) := (rev.1 a).2.mpr on
  have zero : ¬Live X (ask b) := fun yes => zero_ne_one (off.symm.trans ((rev.1 b).2.mp yes))
  refine ⟨i,j,same,(truth _ _).trans (Bool.false_and _),on,off,one,zero,fun rd ok => ?_⟩
  have diff : (label C).target a≠(label C).target b :=
    fun h => zero_ne_one (off.symm.trans (h.symm.trans on))
  have exactRead := SelfRecognition.exact_reply ok rev.1
  refine ⟨(congrFun exactRead _).trans on,(congrFun exactRead _).trans off,fun sameNode => ?_⟩
  have path : ReaderGraph.Path rd (ReaderGraph.atQ rd X (ask a)) (ReaderGraph.atQ rd X (ask b)) := by
    rw [sameNode]
    exact Relation.EqvGen.refl _
  exact ReaderGraph.no_path ok (SelfRecognition.crossed rev.1 a b diff path)

end
end FinalWeave.Reverse
#print axioms FinalWeave.Reverse.one_trace
#print axioms FinalWeave.Reverse.compiled
#print axioms FinalWeave.Reverse.pair_values
#print axioms FinalWeave.Reverse.ordinary
#print axioms FinalWeave.Reverse.incompatible
#print axioms FinalWeave.Reverse.actual_pair
#print axioms FinalWeave.Reverse.separate
