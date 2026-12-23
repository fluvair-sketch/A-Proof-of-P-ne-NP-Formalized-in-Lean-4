import PlainPrice
import CWeightFP

/-! The largest address at a prescribed witness length is obtained by
    doubling the greatest such witness, terminating with 10 and padding
    with ones. The total decoder pairFst stops at either unlike pair. -/
namespace FinalWeave.Payload
open Complexity BarrierRoundTrip
open Stars (W)
open KnotRoundTrip.Next
noncomputable section

def top (x w : W) : W :=
  true :: (SAT.doubleBits w ++ [true,false] ++ List.replicate (2*x.length+3-2*w.length) true)

theorem shape (x w : W) : top x w = Shape.encode (Shores.span x) w := by
  have pad : 2*x.length+3-2*w.length = Shores.span x-(2*w.length+3) := by
    unfold Shores.span
    omega
  rw [top,pad,List.append_assoc]
  rfl

theorem candidate {x w : W} (hit : SAT.ThreeSAT.Witness x w) :
    Thread.candidate x (top x w) := by
  rw [shape]
  exact Shape.accepted hit

private theorem double_lt {u v : W} (size : u.length=v.length) (le : u<v) (a b : W) :
    SAT.doubleBits u ++ a < SAT.doubleBits v ++ b := by
  change List.Lex (· < ·) u v at le
  induction le with
  | nil => simp at size
  | rel h =>
    rw [SAT.doubleBits_cons,SAT.doubleBits_cons,List.cons_append,List.cons_append]
    exact List.Lex.rel h
  | cons _ ih =>
    rw [SAT.doubleBits_cons,SAT.doubleBits_cons]
    simp only [List.cons_append]
    exact List.Lex.cons (List.Lex.cons (ih (by simpa using size)))

theorem dominates {x a w : W} (len : a.length=Shores.span x) (side : Shores.side a=true)
    (size : (Shores.payload a).length=w.length) (le : Shores.payload a ≤ w)
    (bound : w.length ≤ x.length+1) : a ≤ top x w := by
  rw [shape]
  apply le_trans (b := Shape.encode (Shores.span x) (Shores.payload a))
  · cases a with
    | nil => simp [Shores.span] at len
    | cons b v =>
      change b=true at side
      subst b
      change (pairFst v).length=w.length at size
      rw [List.length_cons] at len
      apply Shape.prepend_le
      apply Shape.cap
      unfold Shores.span at *
      change v.length=2*(pairFst v).length+2+(2*x.length+6-(2*(pairFst v).length+3))
      omega
  rcases le.eq_or_lt with h|lt
  · rw [h]
  exact Shape.prepend_le (le_of_lt (double_lt size lt _ _))

theorem top_fp {X Y : W → W} (a : X∈FP) (b : Y∈FP) :
    (fun t => top (X t) (Y t))∈FP := by
  have n := (((UnaryFn.const 2).mul (UnaryFn.length a)).add (UnaryFn.const 3)).sub
    ((UnaryFn.const 2).mul (UnaryFn.length b))
  have dbl := mem_FP_comp b Shape.double_fp
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [true])
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP dbl (constFn_mem_FP [true,false]))
      (n.replicate_mem_FP true))

end
end FinalWeave.Payload

#print axioms FinalWeave.Payload.candidate
#print axioms FinalWeave.Payload.dominates
#print axioms FinalWeave.Payload.top_fp
