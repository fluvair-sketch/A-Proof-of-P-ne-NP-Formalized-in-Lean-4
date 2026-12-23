import SpotExchange
import DChannel

/-! The reversible code preserves variable length (including the
empty word), every projected bit and the exact round-trip section.
Only the first three positions are needed to recode the prefix. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open scoped Classical
noncomputable section

def turn (s : Bool) : W → W
  | a::b::c::t => (if s then a ^^ c else a)::(if s then b else b ^^ c)::c::t
  | u => u

theorem encode_turn (s : Bool) (w : W) :
    turn s w=turn s (w.take 3) ++ w.drop 3 ∧
    turn s (turn s w)=w ∧ (turn s w).length=w.length := by
  rcases w with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  cases s <;> simp [turn]

theorem turn_fp (s : Bool) : turn s∈FP := by
  have h := mem_FP_of_bounded_key (take_mem_FP id_mem_FP (UnaryFn.const 3))
    (L:=3) (fun _ => List.length_take_le _ _) (turn s)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP h (drop_mem_FP id_mem_FP (UnaryFn.const 3))) ?_
  exact fun w => (encode_turn _ _).1.symm

theorem agree (s : Bool) (w : W) :
    Assignment.get (turn s w)=toggle s (Assignment.get w) := by
  funext i
  rcases w with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩
  · rw [fixed s (by rfl)];rfl
  · rw [fixed s (by rfl)];rfl
  · rw [fixed s (by rfl)];rfl
  rcases i with _|_|i
  · cases s <;> rfl
  · cases s <;> rfl
  rw [above s _ (by omega)]
  rfl

theorem tail_three {k : ℕ} (l : 3≤k) (s : Bool) (w : W) :
    (turn s w).drop k=w.drop k := by
  have e : k=3+(k-3) := by omega
  rw [e,←List.drop_drop,←List.drop_drop]
  rcases w with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> rfl

theorem same_answer (s : Bool) (z w : W) :
    ThreeSAT.Witness (text z) (turn s w) ↔ ThreeSAT.Witness (emit s z) w := by
  rw [text,emit,Inside.Channel.truth (typed z),
    Inside.Channel.truth (shape s z),(encode_turn s w).2.2,
    ←CNF.evalTotal_get_internal,←CNF.evalTotal_get_internal,agree,exchange]
  have h : (form s z).encode.length=(plain z).encode.length := unchanged _ _
  rw [h]

theorem same_projection_word (s : Bool) (z w : W) :
    forget z (turn s w)=forget z w ∧ turn s (liftWord z w)=liftWord z w := by
  refine ⟨by rw [forget,tail_three (spacer z)];rfl,?_⟩
  have h : cut z=3+(cut z-3) := (Nat.add_sub_of_le (spacer z)).symm
  rw [liftWord,h,List.replicate_add,List.append_assoc]
  cases s <;> rfl

theorem decision (z : W) : text z∈ThreeSAT.language ↔ asks z := by
  rw [←answer true z,ThreeSAT.mem_language_iff_witness,ThreeSAT.mem_language_iff_witness]
  constructor
  · rintro ⟨w,p⟩
    refine ⟨_,(same_answer true z (turn true w)).mp ?_⟩
    rw [(encode_turn _ _).2.1];exact p
  exact fun ⟨w,p⟩ => ⟨_,(same_answer _ _ _).mpr p⟩

end
end KnotRoundTrip.Next.Spot
