import OwnCubePressFourCost

/-! Pull back all finite observations at once, then transport one
equal-sized opposing pair across the old raw query, the actual
FP public middle word, and all four requests in both directions.
The older compressed target already exposes the truth at a fixed
finite level. This is an equivalence, not a proof of its premise. -/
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

namespace Shared.Four
open PNP.TriangleSimulation (signature signature_refines)
open _root_.Weave.Anchored (Rows Accepts)

abbrev Port := Option (Option (Bool × Bool × Bool))

def observe : Port → Bits → Bits
  | none, z => Fourth.middle z
  | some none, z => Shared.request z
  | some (some (d,a,b)), z => pair (output d (Fourth.middle z)) (label a b)

theorem uniform_port (i : Port) : observe i∈FP := by
  rcases i with _|(_|⟨d,a,b⟩)
  · exact Fourth.first_fp
  · exact mem_FP_pair sender (constFn_mem_FP _)
  exact mem_FP_pair (printed d).2 (constFn_mem_FP _)

theorem pull (k : ℕ) :
    ∃ m, ∀ x y, signature m x=signature m y →
      ∀ i, signature k (observe i x)=signature k (observe i y) := by
  choose n ok using fun i => FixedTests.modulus (uniform_port i) k
  refine ⟨Finset.univ.sup n,fun x y eq i => ?_⟩
  obtain ⟨g,rule⟩ := signature_refines (Finset.le_sup (f:=n) (Finset.mem_univ i))
  have low := congrArg g eq
  rw [rule,rule] at low
  exact ok i x y low

theorem visible :
    ∃ K, ∀ k≥K, ∀ x y, x∈SAT.language → y∉SAT.language →
      signature k (Stored.board x)≠signature k (Stored.board y) := by
  obtain ⟨K,captured⟩ := PNP.ClockBridge.captured_of_mem_P_of_sweep
    PNP.ClockBridge.markedSweep Stored.fast.mem_P
  refine ⟨K,fun k high x y yes no eq => ?_⟩
  have same : Stored.read (Stored.board x) ↔ Stored.read (Stored.board y) :=
    decide_eq_decide.mp ((captured.mono high).constant_on_types eq)
  exact no ((Stored.reads y).mp (same.mp ((Stored.reads x).mpr yes)))

def Mixed (L : Layout) (u : Rows) (k : ℕ) (x y : Bits) :=
  x.length=y.length ∧ x∈SAT.language ∧ y∉SAT.language ∧
  (∀ i, signature k (observe i x)=signature k (observe i y)) ∧
  forced L u k x ∧ forced L u k y ∧
  ∀ dir, opposite L dir u k x ∧ opposite L dir u k y

theorem give (L : Layout) {u : Rows} (legal : Accepts u) {k : ℕ}
    {x y : Bits} (a : x.length=y.length) (yes : x∈SAT.language) (no : y∉SAT.language)
    (all : ∀ i, signature k (observe i x)=signature k (observe i y)) :
    Mixed L u k x y := by
  have old : Shared.view k x=Shared.view k y := all (some none)
  refine ⟨a,yes,no,all,force L legal ⟨⟨_,rfl,yes⟩,⟨_,old.symm,no⟩⟩,
    force L legal ⟨⟨_,old,yes⟩,⟨_,rfl,no⟩⟩,fun dir => ?_⟩
  have eq : signature k (question dir x)=signature k (question dir y) :=
    all (some (some (dir,false,true)))
  constructor
  · intro v w hv hw left right
    exact ⟨(first_law L dir legal).mp left _ yes,Bool.eq_false_iff.mpr
      fun hit => no (second_law L dir y legal right ((transfer dir hw eq).symm.trans hit))⟩
  intro v w hv hw left right
  exact ⟨(transfer dir hv eq).symm.trans ((first_law L dir legal).mp left _ yes),
    Bool.eq_false_iff.mpr (fun hit => no (second_law L dir y legal right hit))⟩

theorem criterion (L : Layout) {u : Rows} (legal : Accepts u) :
    PNP.ArithmeticTransfer.SourceTransfer ↔
    ∀ B, ∃ k≥B, ∃ x y, Mixed L u k x y ∧
      signature k (Stored.board x)≠signature k (Stored.board y) := by
  constructor
  · intro old B
    obtain ⟨K,stored⟩ := visible
    let k := max K B
    obtain ⟨m,all⟩ := pull k
    obtain ⟨φ,ψ,l,r,len,on,off,eq⟩ := equal_inputs
      (Positive.Lap.r1_strength.mp old) id_mem_FP m
    have yes := (actual_sat l).mpr on
    have no := mt (actual_sat r).mp off
    exact ⟨k,le_max_right _ _,φ.encode,ψ.encode,give L legal len yes no (all _ _ eq),
      stored k (le_max_left _ _) _ _ yes no⟩
  intro all
  apply PNP.ArithmeticTransfer.source_iff_no_supply.mpr
  rintro ⟨s⟩
  obtain ⟨k,high,x,y,⟨_,yes,no,same,_⟩,_⟩ := all s.reader.level
  obtain ⟨f,h⟩ := signature_refines high
  have equal := congrArg f (same (some none))
  rw [h,h] at equal
  exact distinguishes s _ _ yes no equal
end Shared.Four

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.pull
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.visible
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.give
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.criterion
