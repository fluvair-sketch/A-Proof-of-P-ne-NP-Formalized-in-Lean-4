import OwnCubePressSameReader

/-! A concrete eight-row test free of any Supply hypothesis. The
thirteen relevant radii are checked by kernel computation. For all
larger clock degrees the data term is identically zero. -/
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

namespace Shared.Binary
open VerifierLift.Binary (raw signal val)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem small_gap (i : Fin 13) :
    5088+10178^(i.val+1)<2*2^(Nat.log2 (10178^(i.val+1))) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
theorem eight : BlindAt 1 := by
  intro x y
  have high : totalSize (3*1)=10176 := by rw [byte_count];rfl
  apply read_iff.mpr
  funext i
  have limit : (totalSize (3*1)).log2=13 := by rw [high];decide
  let j : Fin 13 := ⟨i.val,lt_of_lt_of_eq i.isLt limit⟩
  let m := 10178^(j.val+1)
  have bound : 2^m.log2≤m := ((Nat.log2_eq_iff (by unfold m;positivity : m≠0)).mp rfl).1
  have separate : (frontWord x).length+m<2*2^m.log2 := by
    have a := front_half x
    rw [high] at a
    have b : 5088+m<2*2^m.log2 := small_gap j
    omega
  change signal (question x (fun _ => false)) (j.val+1)=
    signal (question y (fun _ => false)) (j.val+1)
  simp only [signal,VerifierLift.Binary.clock,PNP.TriangleSimulation.radius,same_size,high]
  rw [pair_shape,pair_shape]
  exact rays _ _ _ _ _ (outside (row_size x y) (backWord (fun _ => false))) bound separate

theorem small_message (b : ℕ) : Before 3 b ↔ 3≤b :=
  fully_needed fun x y => read_iff.mp (eight x y)
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.small_gap
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.eight
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.small_message
