import RealCut
import SheetCut

/-! The return along the genuinely twisted branch, the correction by
the known sheet exchange, and the original fused return are different
operators. Only the middle one exposes the support bit without ambiguity. -/
namespace BarrierRoundTrip.Cut
open LivePairs SecondExchange
open Weave.OddCube (Filling Odd conv conv_involutive)
open Weave.Cauchy (encode encode_injective)
open scoped Classical
noncomputable section

def turn (f : Filling) (q : Query) (A : Panel 7) := through f (lane true q A)
def aligned (f : Filling) (q : Query) (A : Panel 7) (r : Filling) := J (turn f q A r)
variable {q : Query} {A : Panel 7} {H : Prop} {f : Filling}

theorem diagonal (h : Routes q A H) (hf : Odd f) (r : Filling) :
    through f (lane false q A) r = r := by
  rw [through,straight h,conv_involutive hf]

theorem off (h : Routes q A H) (hf : Odd f) (r : Filling) :
    turn f q A r = if H then J r else blank := by
  unfold turn through
  rw [crossing h]
  by_cases hit : H
  · rw [ite_eq_left hit,ite_eq_left hit,commute,conv_involutive hf]
  · rw [ite_eq_right hit,ite_eq_right hit,zero]

theorem opened (h : Routes q A H) (hf : Odd f) (r : Filling) :
    aligned f q A r = if H then r else blank := by
  rw [aligned,off h hf]
  by_cases hit : H
  · rw [ite_eq_left hit,ite_eq_left hit,twice]
  · rw [ite_eq_right hit,ite_eq_right hit]
    rfl

theorem second_lap (h : Routes q A H) (hf : Odd f) (r : Filling) :
    turn f q A (turn f q A r) = aligned f q A r := by
  rw [off h hf,off h hf,opened h hf]
  by_cases hit : H <;> simp [hit,twice]

theorem fused (h : Routes q A H) (hf : Odd f) (r : Filling) :
    DoublePass.pass f q A r = if H then merged f r else r := by
  rw [DoublePass.pass,before_merge,straight h,crossing h]
  by_cases hit : H
  · rw [ite_eq_left hit,ite_eq_left hit]
    rfl
  · rw [ite_eq_right hit,ite_eq_right hit]
    have empty (s : Filling) : union s blank = s := by funext i; exact Bool.or_false _
    rw [empty,conv_involutive hf]

theorem stable_after_one (h : Routes q A H) (hf : Odd f) (r : Filling) :
    DoublePass.pass f q A (DoublePass.pass f q A r) = DoublePass.pass f q A r := by
  rw [fused h hf,fused h hf]
  by_cases hit : H <;> simp [hit,idempotent hf]

theorem detects (h : Routes q A H) (hf : Odd f) {r : Filling} (hr : Odd r) :
    (encode (DoublePass.pass f q A r) = encode r ↔ ¬H) ∧
    (encode (aligned f q A r) = encode r ↔ H) := by
  have inject (x : Filling) : encode x = encode r ↔ x=r :=
    ⟨encode_injective,fun eq => congrArg encode eq⟩
  have moves := odd_moves hr
  have full : blank ≠ r := by
    intro e
    apply moves
    rw [← e]
    rfl
  rw [inject,inject,fused h hf,opened h hf]
  by_cases hit : H <;> simp [hit,fixed hf,moves,full]

/-- A single odd marker suffices on this promised family. If the
off-diagonal route is present, the correction is an identity. The fused
pass is then non-injective, and no later decoder can undo it. -/
theorem alternatives (h : Routes q A H) (hf : Odd f) :
    (H → (turn f q A = J ∧ aligned f q A = id ∧
      (∀ r, turn f q A (turn f q A r) = r) ∧
      ¬∃ d : Filling → Filling, ∀ r, d (DoublePass.pass f q A r) = r)) ∧
    (¬H → (turn f q A = (fun _ => blank) ∧ DoublePass.pass f q A = id)) := by
  constructor
  · intro hit
    refine ⟨funext fun r => by rw [off h hf,ite_eq_left hit],
      funext fun r => by rw [opened h hf,ite_eq_left hit];rfl,
      fun r => by rw [second_lap h hf,opened h hf,ite_eq_left hit],?_⟩
    rintro ⟨d,left⟩
    apply not_injective f
    intro r s e
    have a := left r
    have b := left s
    rw [fused h hf,ite_eq_left hit,e] at a
    rw [fused h hf,ite_eq_left hit] at b
    exact a.symm.trans b
  · intro no
    exact ⟨funext fun r => by rw [off h hf,ite_eq_right no],
      funext fun r => by rw [fused h hf,ite_eq_right no];rfl⟩

theorem two_values (h : Routes q A H) (hf : Odd f) (hit : H) :
    encode (turn f q A f) ≠ encode f ∧
    encode (turn f q A (turn f q A f)) = encode f ∧
    encode (DoublePass.pass f q A (DoublePass.pass f q A f)) ≠ encode f := by
  refine ⟨?_,?_,?_⟩
  · rw [off h hf,ite_eq_left hit]
    exact fun eq => odd_moves hf (encode_injective eq)
  · rw [second_lap h hf,opened h hf,ite_eq_left hit]
  · rw [stable_after_one h hf]
    exact fun eq => (detects h hf hf).1.mp eq hit

end
end BarrierRoundTrip.Cut
#print axioms BarrierRoundTrip.Cut.opened
#print axioms BarrierRoundTrip.Cut.second_lap
#print axioms BarrierRoundTrip.Cut.stable_after_one
#print axioms BarrierRoundTrip.Cut.detects
#print axioms BarrierRoundTrip.Cut.alternatives
#print axioms BarrierRoundTrip.Cut.two_values
