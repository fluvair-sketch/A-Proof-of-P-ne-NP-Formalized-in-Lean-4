import OwnCubePressSeam

/-! All legal readers below a given level are subject to the same
evidence class on prefix 01. A positive and a negative occurrence
in that class impose opposite answers on every such pair, before
choosing the individual decoders. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Shared
open PNP.Transfer (Reader)
open PNP.TriangleSimulation (signature)
open _root_.Weave.Anchored (Rows Accepts)
open PNPBlueprint.FixedAlternation.NativeSafety (nativeStepWordEq_FP)

def view (k : ℕ) (z : Bits) := signature k (pair (send z) [false,true])
def yes (k : ℕ) (v : List ℕ) := ∃ z, view k z=v ∧ z∈SAT.language
def no (k : ℕ) (v : List ℕ) := ∃ z, view k z=v ∧ z∉SAT.language
def mixed (k : ℕ) (z : Bits) := yes k (view k z) ∧ no k (view k z)
def forced (L : Layout) (u : Rows) (k : ℕ) (z : Bits) :=
  ∀ a b : Reader, a.level≤k → b.level≤k → side L u a false → side L u b true →
    answer a z=true ∧ answer b z=false

def separated (k : ℕ) :=
  ∀ z v, signature k (pair (send z) [false,false])≠view k v

theorem level : ∃ N, ∀ k≥N, separated k := by
  let L : Language := {x | pairSnd x=[false,false]}
  have fp : L∈Complexity.P :=
    FPPred.mem_P (nativeStepWordEq_FP pairSnd_mem_FP (constFn_mem_FP _))
  obtain ⟨N,test⟩ := PNP.ClockBridge.captured_of_mem_P_of_sweep
    PNP.ClockBridge.markedSweep fp
  refine ⟨N,fun k high z v eq => ?_⟩
  have issue := (test.mono high).constant_on_types
    (u:=pair (send z) [false,false]) (v:=pair (send v) [false,true]) eq
  simp [L] at issue

theorem same {k : ℕ} {r : Reader} (bound : r.level≤k) {z t : Bits}
    (agree : view k z=view k t) : answer r z=answer r t := by
  obtain ⟨f,get⟩ := PNP.TriangleSimulation.signature_refines bound
  have eq := congrArg f agree
  unfold view at eq
  rw [get,get] at eq
  exact congrArg r.decode eq

theorem force (L : Layout) {u : Rows} (legal : Accepts u) {k : ℕ} {z : Bits}
    (bad : mixed k z) : forced L u k z := by
  obtain ⟨⟨v,eq,yep⟩,⟨w,eq',neg⟩⟩ := bad
  intro a b α β left right
  refine ⟨(same α eq).symm.trans ((positive L legal).mp left _ yep),?_⟩
  exact Bool.eq_false_iff.mpr fun hit =>
    neg (((negative L legal).mp right w).1 ((same β eq').trans hit))

def easy (mode : Bool) : Language :=
  {x | if mode then pairSnd x=[false,false] else pairSnd x=[false,true]}

theorem each_easy (L : Layout) {u : Rows} (legal : Accepts u) :
    ∃ N, ∀ k≥N, ∃ a b : Reader, a.level=k ∧ b.level=k ∧
      side L u a false ∧ side L u b true ∧ ∀ z, answer a z=true ∧ answer b z=false := by
  have fast (mode) : easy mode∈Complexity.P := by
    cases mode
    · exact FPPred.mem_P (nativeStepWordEq_FP pairSnd_mem_FP (constFn_mem_FP [false,true]))
    exact FPPred.mem_P (nativeStepWordEq_FP pairSnd_mem_FP (constFn_mem_FP [false,false]))
  obtain ⟨i,ix⟩ := PNP.ClockBridge.captured_of_mem_P_of_sweep PNP.ClockBridge.markedSweep (fast false)
  obtain ⟨j,jx⟩ := PNP.ClockBridge.captured_of_mem_P_of_sweep PNP.ClockBridge.markedSweep (fast true)
  refine ⟨max i j,fun k h => ?_⟩
  obtain ⟨a,h₁⟩ := ix.mono (by omega : i≤k)
  obtain ⟨b,h₂⟩ := jx.mono (by omega : j≤k)
  let A : Reader := ⟨k,a⟩
  let B : Reader := ⟨k,b⟩
  have first (z) : answer A z=true := by simp [answer,A,Reader.answers,h₁,easy]
  have second (z) : answer B z=false := by simp [answer,B,Reader.answers,h₂,easy]
  refine ⟨A,B,rfl,rfl,(positive L legal).mpr (fun z _ => first z),
    (negative L legal).mpr (fun z => ?_),fun z => ⟨first z,second z⟩⟩
  exact ⟨fun yes => (Bool.false_ne_true ((second z).symm.trans yes)).elim,
    fun _ => by simp [B,Reader.answers,h₂,easy]⟩

end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.level
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.same
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.force
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.each_easy
