import ThirdNeighborTest
import ThirdCalibration

/-! One fixed checker and one reduction for both machines. Only
the first bit of the short packet selects the transition table. The
input 01, the serialized guard, length, clock and all other parameters
stay fixed. The distinction is per code, not a NO claim for all codes. -/
namespace CoastlineQ.Neighbor
open Complexity Complexity.TM Complexity.CircuitCode
open NativeJoin Elevator
open scoped Classical
noncomputable section

def pkt (b : Bool) : List Bool := b::List.replicate 15 false
def yesPkg : Language := {p | p=pkt false ∨ p=pkt true}
def idBit (p : List Bool) := decide (p=pkt true)
def raw (b : Bool) (z : List Bool) : Prop :=
  ∃ G : RawCircuit, RawCircuit.decode? (pairFst z)=some G ∧ verify b G (pairSnd z)=true
def body : Language := {x | pairFst (pairFst x)∈yesPkg ∧
  ((pairSnd x).length≠257 ∨ ((pairSnd (pairFst x)).length≤4096 ∧
    raw (idBit (pairFst (pairFst x))) (Calibration.key x)))}

theorem valid (b : Bool) : pkt b∈yesPkg := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem rules : Cross.Rows yesPkg body Calibration.width Calibration.q := by
  let p := fun x : List Bool => pairFst (pairFst x)
  have fast : p∈FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have u := Middle.word_eq fast (constFn_mem_FP (pkt false))
  have v := Middle.word_eq fast (constFn_mem_FP (pkt true))
  have c := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have small := FPPred.le (UnaryFn.length c) (UnaryFn.const 4096)
  have l := UnaryFn.length pairSnd_mem_FP
  have r : FPPred (fun x => (pairSnd x).length=257) :=
    ((FPPred.le l (UnaryFn.const 257)).and
      (FPPred.le (UnaryFn.const 257) l)).of_iff (fun _ => le_antisymm_iff.symm)
  have k : Calibration.key ∈ FP := mem_FP_pair (take_mem_FP c (UnaryFn.const 4096))
    (take_mem_FP pairSnd_mem_FP (UnaryFn.const 257))
  have bound : ∀ x, (Calibration.key x).length≤8451 := by
    intro x
    rw [Calibration.key,pair_length]
    have a := List.length_take_le 4096 (pairSnd (pairFst x))
    have b := List.length_take_le 257 (pairSnd x)
    omega
  have use (b : Bool) := FPPred.of_bounded_key k bound (raw b)
  have decided : FPPred (fun x => raw (idBit (p x)) (Calibration.key x)) := by
    apply ((v.and (use true)).or (v.not.and (use false))).of_iff
    intro x
    by_cases pos : p x=pkt true <;> simp [idBit,pos]
  refine ⟨((u.or v).and (r.not.or (small.and decided))).mem_P,
    Calibration.rules.bound,?_,?_⟩
  · intro p c r h
    have ok := h.1
    rw [pairFst_pair,pairFst_pair] at ok;exact ok
  · intro p c r v off
    simp only [body,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
    exact ⟨v,Or.inl off⟩

theorem link (b : Bool) :
    Bridge.Link yesPkg body Calibration.width (pkt b) (desc b) 35 Test.deadline (start b) (state b) := by
  refine ⟨valid b,rfl,?_⟩
  intro G within r len
  rw [show (pkt b).length=16 by simp [pkt]] at within
  have budget : G.encode.length≤4096 := within
  have l : r.length=257 := len
  have flag : idBit (pkt b)=b := by cases b <;> decide
  simp only [body,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,valid,flag,Calibration.key,
    List.take_of_length_le budget,List.take_of_length_le l.le,l,ne_eq,not_true_eq_false,
    false_or,true_and,budget,raw]
  rw [(RawCircuit.decode?_eq_some_iff_internal _ _).mpr rfl]
  simp [verify,machine]

theorem short (b : Bool) : (code 35).encode.length≤(pkt b).length^3 := by
  rw [price (by decide : 0<35),show (pkt b).length=16 by simp [pkt]]
  decide

theorem view (b : Bool) :
    Pass bodyᶜ Calibration.q (pkt b) (code 35).encode ↔ paid b := by
  rw [Cross.row_iff rules]
  constructor
  · rintro ⟨_,all⟩
    refine ⟨short b,fun r len => ?_⟩
    have l := len.trans (link b).size.symm
    exact ((link b).row _ (short b) r l).mp (all _ l)
  · intro h
    exact ⟨valid b,fun r len =>
      ((link b).row _ (short b) r len).mpr (h.2 r (len.trans (link b).size))⟩

theorem reinforce (b : Bool) (ok : History.Correct (machine b) inputTask) :
    (code 35).encode.length≤(pkt b).length^3 ∧
    (∀ r : List Bool, r.length=257 → pair (pair (pkt b) (code 35).encode) r∈body) ∧
    Original yesPkg Calibration.width body (pkt b) := by
  have all := ((Cross.row_iff rules _ _).mp ((view b).mpr ((paid_iff b).mpr ok))).2
  exact ⟨short b,all,valid b,_,short b,all⟩

/-- For one and the same checker, crossing on this particular code
is equivalent to being wrong on the *other input*, the empty word. -/
theorem opposite :
    ∃ f ∈ FP, CorrectReduction bodyᶜ Calibration.q f ∧
    ∀ b : Bool, ∀ n (M : TM n),
      let z := panel f (pkt b) (code 35).encode
      let t := Third.Wide.port z
      Third.Wide.event (Third.Cache.machine M) z t ∧
      (Cross.clears (Third.Cache.machine M) z t ↔ b=true) ∧
      (Third.Tail.base z∈Circuit.closed ↔ Third.Verdict (machine b) [] false) ∧
      (Third.Tail.base z∈Circuit.closed ↔ History.Correct (machine b) inputTask) := by
  obtain ⟨f,fast,red⟩ := reduce_bad _ (P_compl rules.poly) Calibration.q
  refine ⟨f,fast,red,fun b n M => ?_⟩
  intro z t
  have ev := Third.Wide.cacheEvent M z
  have pass := (view b).trans ((paid_iff b).trans (correct b))
  have word := (exact_row red (pkt b) (code 35).encode).2.2.2.2.1.trans (view b)
  refine ⟨ev,(Cross.pointwise red ev).2.2.1.symm.trans ?_,
    word.trans (from_other b),word.trans (paid_iff b)⟩
  rw [pass];cases b <;> decide

end
end CoastlineQ.Neighbor
#print axioms CoastlineQ.Neighbor.rules
#print axioms CoastlineQ.Neighbor.link
#print axioms CoastlineQ.Neighbor.reinforce
#print axioms CoastlineQ.Neighbor.opposite
