import OwnCubePressUnlimited

/-! An equal pattern of changed bits gives equal sums of the
two binary signals, without any assumption about the clock.
The relation is preserved by the project's literal encoding,
word concatenation and exact pairing. -/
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
open VerifierLift.Binary (val signal raw)
open PNP.TriangleSimulation (symbolAt)

inductive Delta : Bits → Bits → Bits → Bits → Prop
  | empty : Delta [] [] [] []
  | cons {a b c d : Bool} {x y z t : Bits} (agree : a=b ↔ c=d) (tail : Delta x y z t) :
      Delta (a::x) (b::y) (c::z) (d::t)

namespace Delta
variable {x y z t a b c d : Bits}

theorem refl (x : Bits) : Delta x x x x := by
  induction x with
  | nil => exact .empty
  | cons v x ih => exact .cons Iff.rfl ih

theorem join (u : Delta x y z t) (v : Delta a b c d) :
    Delta (x++a) (y++b) (z++c) (t++d) := by
  induction u with
  | empty => exact v
  | cons agree tail ih => exact .cons agree ih

theorem dup (u : Delta x y z t) :
    Delta (doubleBits x) (doubleBits y) (doubleBits z) (doubleBits t) := by
  induction u with
  | empty => exact .empty
  | cons agree tail ih =>
    simp only [doubleBits_cons]
    exact .cons agree (.cons agree ih)

theorem signed {i : ℕ} {l r s t : Bool} (test : l=r ↔ s=t) :
    Delta (Lit.encodeRaw ⟨l,i⟩) (Lit.encodeRaw ⟨r,i⟩)
      (Lit.encodeRaw ⟨s,i⟩) (Lit.encodeRaw ⟨t,i⟩) := .cons test (refl _)

def valAt (x : Bits) (i : ℕ) : Fin 2 := if x[i]?=some true then 1 else 0

theorem atBit (u : Delta x y z t) (i : ℕ) :
    valAt x i+valAt y i=valAt z i+valAt t i := by
  induction u generalizing i with
  | empty => rfl
  | @cons a b c d x y z t rule tail ih =>
    cases i with
    | succ i => exact ih i
    | zero =>
      cases a <;> cases b <;> cases c <;> cases d <;>
        first | rfl | simp [valAt] at rule ⊢
      all_goals decide

theorem add (u : Delta x y z t) :
    VerifierLift.Binary.active x+VerifierLift.Binary.active y=
      VerifierLift.Binary.active z+VerifierLift.Binary.active t := by
  funext i
  cases i with
  | negSucc _ => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ j =>
      have project (w : Bits) : VerifierLift.Binary.active w (.ofNat (j+1))=valAt w j := by
        cases h : w[j]? with
        | none => simp [VerifierLift.Binary.active,symbolAt,valAt,h]
        | some a => cases a <;> simp [VerifierLift.Binary.active,symbolAt,valAt,h]
      simp only [Pi.add_apply,project]
      exact atBit u j

theorem carry (u : Delta x y z t) (n : ℕ)
    (same : val n (VerifierLift.Binary.active x)=val n (VerifierLift.Binary.active y)) :
    val n (VerifierLift.Binary.active z)=val n (VerifierLift.Binary.active t) := by
  have r := congrArg (val n) u.add
  simp only [val,VerifierLift.Binary.affine] at r
  unfold val at same
  rw [same,VerifierLift.Binary.double] at r
  exact add_right_cancel (r.symm.trans (VerifierLift.Binary.double _).symm)
end Delta
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.Delta.join
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.Delta.dup
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.Delta.carry
