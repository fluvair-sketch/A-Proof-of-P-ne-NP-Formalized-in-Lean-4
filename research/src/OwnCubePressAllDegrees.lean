import OwnCubePressEscape

/-! Increasing a two-state clock degree cannot recover arbitrarily
many independent tests on an even-length paired input. Iterating
the existing parity identity decimates by 2^d. Once this spacing
exceeds the data length, the data contribution vanishes. -/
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
open VerifierLift.Binary (val flow signal raw tags)
open PNP.TriangleSimulation (signature radius symbolAt)
open LivePairs (Query)

theorem decimate (d n : ℕ) (x : ℤ → Fin 2) :
    val (2^d*n) x=val n (fun j => x ((2:ℤ)^d*j)) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    have step : val (2*(2^d*n)) x=val (2^d*n) (fun j => x (2*j)) := by
      simpa only [val,mul_zero] using VerifierLift.Binary.square x (2^d*n) 0
    rw [pow_succ',Nat.mul_assoc,step,ih]
    simp only [pow_succ',mul_assoc]

theorem beyond (x : Bits) (i : ℤ) (h : i≤0 ∨ (x.length:ℤ) < i) :
    VerifierLift.Binary.active x i=0 := by
  cases i with
  | negSucc _ => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ j =>
      change (↑(j+1:ℕ):ℤ)≤0 ∨ (x.length:ℤ)<(↑(j+1:ℕ):ℤ) at h
      have outside : x.length≤j := by omega
      simp [VerifierLift.Binary.active,symbolAt,List.getElem?_eq_none outside]

theorem no_data (x : Bits) {d : ℕ} (past : x.length<2^d) :
    (fun i : ℤ => VerifierLift.Binary.active x ((2:ℤ)^d*i))=(fun _ => 0) := by
  funext i
  apply beyond
  by_cases low : i≤0
  · exact .inl (mul_nonpos_of_nonneg_of_nonpos (by positivity) low)
  have high : (x.length:ℤ)<(2:ℤ)^d := by exact_mod_cast past
  exact .inr (high.trans_le (le_mul_of_one_le_right (by positivity) (by omega)))

theorem zero (m : ℕ) (i : ℤ) : flow (fun _ => 0) m i=0 := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [flow,VerifierLift.Binary.next,ih,ih,add_zero]

theorem silent (q : Query) (d : ℕ) (even : 2∣(raw q).length+2)
    (past : (raw q).length<2^d) : signal q d=0 := by
  obtain ⟨n,eq⟩ := even
  rw [signal,VerifierLift.Binary.clock,PNP.TriangleSimulation.radius,eq,
    mul_pow,decimate,no_data _ past,val,zero]

variable {E : ℕ}
def totalSize (E : ℕ) := (raw (question (E:=E) (fun _ => false) (fun _ => false))).length

theorem same_size (x y : Input E) : (raw (question x y)).length=totalSize E := by
  rw [raw,question]
  simp only [totalSize,raw,question,pair_length]
  rw [equal_length x y (fun _ => false) (fun _ => false)]

theorem even (x y : Input E) : 2 ∣ (raw (question x y)).length+2 := by
  simp only [raw,question,pair_length,List.length_cons,List.length_nil]
  exact ⟨(send (code x y)).length+3,by omega⟩

theorem quiet (x y : Input E) {d : ℕ} (high : Nat.log2 (totalSize E)<d) :
    signal (question x y) d=0 := by
  apply silent _ _ (even x y)
  rw [same_size]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) high)
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.decimate
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.silent
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.quiet
