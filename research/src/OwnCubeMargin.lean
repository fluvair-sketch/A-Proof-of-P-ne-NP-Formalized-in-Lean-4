import OwnCubeCharge
import OwnCubeStay

/-! The actual additive charge for the parking restriction.
A successful home test supplies arity and syntax even when the
original candidate was an arbitrary bit string. -/
namespace CoastlineQ.Own.Cube.Pinned
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Quant Migrate
open Saturation hiding W
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {k : ℕ} (A : TM k) {i j : ℕ} {r c : W} {C : RawCircuit} {T : Finset W}

def fee (n : ℕ) := Charge.extra (width (2*n+3)) (Nat.sqrt (2*n^3)) (copies A*(2*n+3+1))

private theorem mono {w a b x y : ℕ} (g : a≤b) (d : x≤y) :
    Charge.extra w a x≤Charge.extra w b y := by
  unfold Charge.extra
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem typedAt (P : Packet) (C : RawCircuit) {s : W} (len : s.length=width P.w)
    (bit : Binary.observe C s=true) : C.WellFormed (width P.w) := by
  rw [←len,←RawCircuit.eval?_isSome_iff_internal]
  change (C.eval? s).getD false=true at bit
  cases e : C.eval? s with
  | none => rw [e] at bit;exact (Bool.false_ne_true bit).elim
  | some _ => rfl

theorem wellformed (h : Head.home A i r) (ok : demand (Shore.page A i) c r) :
    ∃ C : RawCircuit, c=C.encode ∧ C.WellFormed (width (Select.packet A i).w) := by
  obtain ⟨C,eq,trueBit⟩ := (Head.answer_fact h).mp ok
  exact ⟨C,eq,typedAt (Select.packet A i) C (fixed _ _ _) trueBit⟩

theorem append_test (norm : Reset.marked A)
    (shape : C.WellFormed (width (Select.packet A i).w))
    (short : C.encode.length≤(Shore.page A i).length^3) :
    ∃ G : RawCircuit, G.WellFormed (width (Select.packet A i).w) ∧
      G.encode.length≤C.encode.length+fee A (Shore.page A i).length ∧
      ∀ r, (Relevant A i r → demand (Shore.page A i) C.encode r) →
        demand (Shore.page A i) G.encode r := by
  let P := Select.packet A i
  obtain ⟨D,w,h,test⟩ := build A i
  obtain ⟨G,formed,more,rule⟩ := Charge.add (P:=P) shape w
  refine ⟨G,formed,more.trans (Nat.add_le_add_left ?_ _),
    fun _ ok => transport A norm test rule ok⟩
  have clk : P.w=2*(Shore.page A i).length+3 := Shore.time_level A i
  change Charge.extra (width P.w) _ _≤_
  change D.length≤copies A*(P.w+1) at h
  rw [clk] at h ⊢
  exact mono (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 short)) h

theorem whole (norm : Reset.marked A)
    (shape : C.WellFormed (width (Select.packet A i).w))
    (budget : C.encode.length+fee A (Shore.page A i).length≤(Shore.page A i).length^3)
    (pass : ∀ r∈T, Relevant A i r → demand (Shore.page A i) C.encode r) :
    FinalWeave.Cube.fits (Shore.page A i) T := by
  obtain ⟨G,_,len,ok⟩ := append_test A norm shape ((Nat.le_add_right ..).trans budget)
  exact ⟨G.encode,len.trans budget,fun r m => ok r (pass r (Finset.mem_toList.mp m))⟩

theorem remaining (norm : Reset.marked A) (real : Shore.real A i)
    (big : 131072≤(Shore.page A i).length) (core : Core (Shore.page A i) T)
    (budget : c.length+fee A (Shore.page A i).length≤(Shore.page A i).length^3) :
    ∃ r∈T, Relevant A i r ∧ ¬demand (Shore.page A i) c r := by
  by_contra! all
  obtain ⟨D,only⟩ := Head.real_test real big
  obtain ⟨z,⟨inside,label⟩,_⟩ := Head.unique (C:=D) only core
  have use : Relevant A i z := by
    have init : decode A i z=some (.initial (Head.startPair (Select.packet A i))) := label
    rw [Relevant,init]
    trivial
  obtain ⟨C,rfl,wf⟩ := wellformed A label (all z inside use)
  exact core.whole (whole A norm wf budget all)

end
end CoastlineQ.Own.Cube.Pinned
#print axioms CoastlineQ.Own.Cube.Pinned.append_test
#print axioms CoastlineQ.Own.Cube.Pinned.remaining
