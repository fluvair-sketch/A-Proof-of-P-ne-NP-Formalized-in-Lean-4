import OwnCubePressMiddle

/-! The literal public paired input has many physical cuts, in
addition to binary blindness. Apply the existing crossing-sequence
theorem at the actual word length with the marked prefix language.
The polynomial product bound does not exceed all polynomial clocks. -/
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

namespace Shared.Binary.Cut
variable {u n : ℕ} {M : TM n} {T S : ℕ → ℕ} {L : Language}

theorem relation (x y : Input u) :
    input x y∈PNP.PrefixLanguage.language ↔ x=y := by
  have inject : Function.Injective (grow (u:=u)) := Pairs.extend_inj (by omega)
  rw [input,request,PNP.PrefixLanguage.language,mem_pairLang_pair,Shared.truth,
    Binary.truth,inject.eq_iff]
  simp

def Reads (L : Language) (u : ℕ) := ∀ x y : Input u, input x y∈L ↔ x=y

theorem first_length (x y : Input u) : (beginning x).length=(beginning y).length := by
  have h := row_size (grow x) (grow y)
  rw [segment,segment,List.length_append,List.length_append] at h
  exact Nat.add_right_cancel h

def board (ok : Reads L u) : Dense.Printed Lᶜ (Input u) (totalSize (3*u)) (864*u^3) where
  input := input
  left := beginning
  gap := middle u
  right := endPart
  first := (beginning (base u)).length
  same := fun x => first_length x _
  space := length u
  concat := real
  length := fun x y => same_size (grow x) (grow y)
  truth := fun x y => not_congr (ok x y)

theorem bill (ok : Reads L u) (run : M.DecidesInTimeSpace L T S) :
    864*u^4≤Multiple.exponent M (S (totalSize (3*u)))*T (totalSize (3*u)) := by
  have bound := Columns.physical (board ok) (h:=u) (by simp [Input]) run
  rw [show 864*u^4=u*(864*u^3) by ring]
  exact bound

theorem test :
    ∃ D∈Complexity.P, ∀ u, Reads D u := by
  have pred := Scan.clear_fp.comp pairFst_mem_FP
  refine ⟨_,pred.mem_P,fun u x y => ?_⟩
  have inject : Function.Injective (grow (u:=u)) := Pairs.extend_inj (by omega)
  change Scan.clear (pairFst (input x y)) ↔ _
  rw [input,request,pairFst_pair,Scan.classify,inject.eq_iff]

theorem released_cost (run : M.DecidesInTimeSpace PNP.PrefixLanguage.language T S) (u : ℕ) :
    864*u^4≤Multiple.constant M*((S (totalSize (3*u))+1)*T (totalSize (3*u))) := by
  have a := bill (u:=u) relation run
  rw [←Nat.mul_assoc]
  exact a.trans (Nat.mul_le_mul_right _ (Multiple.linear _ _))

theorem input_size (u : ℕ) (pos : 0<u) :
    totalSize (3*u)≤10176*u^3 := by
  have low : u≤u^2 := Nat.le_self_pow (by decide) u
  have high : u^2≤u^3 := Nat.pow_le_pow_right pos (by decide)
  rw [byte_count];nlinarith

theorem floor (pos : 0<u) (ok : Reads L u) (run : M.DecidesInTimeSpace L T S) :
    let N := totalSize (3*u)
    864^3*N^4≤10176^4*(Multiple.constant M*((S N+1)*T N))^3 := by
  have b := bill ok run
  have a := b.trans (Nat.mul_le_mul_right _ (Multiple.linear M _))
  rw [Nat.mul_assoc] at a
  calc
    _ ≤ 864^3*(10176*u^3)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (input_size u pos) _)
    _ = 10176^4*(864*u^4)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)
end Shared.Binary.Cut

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.Cut.relation
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.Cut.bill
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.Cut.released_cost
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.Cut.floor
