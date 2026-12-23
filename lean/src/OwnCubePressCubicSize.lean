import OwnCubePressAllDegrees

/-! Exact size of the full marked inputs in this family, including
every repeated unary name. No length is inferred from an asymptotic
estimate. From E=22 onward at least half the rows survive the count. -/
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
open Feasible.Pins (atIndex extra)
open VerifierLift.Binary (raw)
variable {E : ℕ}

theorem pins_size (v : Bits) (n : ℕ) :
    (CNF.encode ((List.range n).map (atIndex v))).length=3*n^2+11*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,CNF.encode_append,
      List.length_append,ih]
    simp only [atIndex,Elevator.Middle.clause,CNF.encode_cons,CNF.encode_nil,List.length_append,
      Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,
      List.length_cons,List.length_nil]
    ring

theorem puzzle_size (x y : Input E) :
    (puzzle x y).encode.length=6*E^2+22*E := by
  simp only [puzzle,CNF.encode_append,List.length_append,units,extra,List.length_ofFn,pins_size]
  ring

theorem fresh_start (E : ℕ) : offset E=6*E^2+42*E+15 := by
  rw [offset,Guard.counter,Fan.initial (legal _ _),puzzle_size,puzzle,List.length_append,size]
  ring

theorem byte_count (E : ℕ) :
    totalSize E=96*E^3+700*E^2+404*E+72 := by
  have start : pinFirst.encode.length=14 := by decide
  simp only [totalSize,raw,question,pair_length,cost,puzzle_size,fresh_start,start,
    List.length_cons,List.length_nil]
  ring

theorem enough (n : ℕ) (large : 22≤n) : 2*totalSize n≤2^n := by
  induction n,large using Nat.le_induction with
  | base => rw [byte_count];decide
  | succ n lo ih =>
    have keep : totalSize (n+1)≤2*totalSize n := by
      rw [byte_count,byte_count]
      have high : 22*n≤n^2 := by nlinarith
      have next : 22*n^2≤n^3 := by
        rw [pow_succ n 2]
        exact (Nat.mul_comm 22 (n^2)).trans_le (Nat.mul_le_mul_left _ lo)
      nlinarith
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (keep.trans ih)

theorem cap (E : ℕ) : 2^Nat.log2 (totalSize E)≤totalSize E := by
  have positive : totalSize E≠0 := by rw [byte_count];omega
  exact ((Nat.log2_eq_iff positive).mp rfl).1
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.puzzle_size
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.byte_count
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.enough
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.cap
