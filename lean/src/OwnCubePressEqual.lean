import OwnCubePressFirst
import FeasibleLengths
import CubeSecondSeries

/-! Push a true equal-length fork through a prescribed FP map.
The level is pulled back before choosing the fork. The words
produced here are well-formed exact 3-CNFs of equal encoded size;
a generic SAT reduction need not preserve that size. -/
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
open PNP.TriangleSimulation (signature)
open EqualReturn
open Feasible.Pins (build build_fp extra)
open FixedTests (packed)
open LiveFork (child)

theorem equal_inputs (sep : Complexity.P≠Complexity.NP) {f : Bits → Bits} (fp : f∈FP)
    (k : ℕ) :
    ∃ φ ψ : CNF, φ.Is3CNF ∧ ψ.Is3CNF ∧ φ.encode.length=ψ.encode.length ∧
      φ.Satisfiable ∧ ¬ψ.Satisfiable ∧
      signature k (f φ.encode)=signature k (f ψ.encode) := by
  obtain ⟨l,fall⟩ := FixedTests.modulus (mem_FP_comp build_fp fp) k
  let s := SixPorts.asScreen Ports.rack
  obtain ⟨p,q,_,a,b,physical,agreed⟩ := Ports.criterion.mp
    (Positive.Lap.r1_strength.mpr sep) l
  have left := s.carries p false a
  have right := s.carries q true b
  obtain ⟨⟨φ,e,shape⟩,good⟩ := Feasible.Pins.forced left
  obtain ⟨⟨ψ,d,shape₂⟩,bad⟩ := Feasible.Pins.forced right
  have width : (Feasible.Pins.word (s.stage p)).length=(Feasible.Pins.word (s.stage q)).length := by
    change EqualReturn.Physical (s.stage p) (s.stage q) at physical
    obtain ⟨same,len,_⟩ := EqualReturn.lengths physical
    have size : ((s.stage p).2++[false]).length=((s.stage q).2++[false]).length := by
      simp [len]
    simp only [Feasible.Pins.word,Feasible.Pins.build,packed,child,LiveFork.append,pairFst_pair,pairSnd_pair,
      List.length_append,same,Feasible.Pins.size size]
  have atChild : signature l (packed (child (s.stage p) false))=
      signature l (packed (child (s.stage q) false)) :=
    congrFun (congrArg Prod.snd agreed) false
  have seen : signature k (f (Feasible.Pins.word (s.stage p)))=
      signature k (f (Feasible.Pins.word (s.stage q))) := fall _ _ atChild
  have yes : φ.encode∈SAT.language := e ▸ good.mpr rfl
  have no : ψ.encode∉SAT.language := fun h =>
    Bool.false_ne_true (bad.mp (d.symm ▸ h))
  have sat (θ : CNF) (form : θ.Is3CNF) : θ.encode∈SAT.language ↔ θ.Satisfiable := by
    rw [ThreeSAT.mem_language_iff_reduction_mem,Twin.direct rfl form,
      ThreeSAT.encode_mem_language_iff,and_iff_right form]
  rw [sat φ shape] at yes
  have fail := mt (sat ψ shape₂).mpr no
  rw [e,d] at width seen
  exact ⟨φ,ψ,shape,shape₂,width,yes,fail,seen⟩
end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.equal_inputs
