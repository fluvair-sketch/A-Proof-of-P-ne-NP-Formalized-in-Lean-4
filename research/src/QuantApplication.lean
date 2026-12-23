import QuantJoinPair

/-! Actual encoded candidates on one fixed calibration packet.
The two smaller local guards are each defeated by a native KEEP.
The conjunction is a member of the same checker at the same cap.
The outside verifier is restricted to two fixed 40-bit packets. -/
namespace CoastlineQ.Quant.PairDemo
open Complexity Complexity.CircuitCode Elevator
open KnotRoundTrip.Next.Coast
open Native (Bits)
open scoped Classical
noncomputable section

def solo (flag : Bool) :=
  (Print.stageFormula 83 (G flag) .tru).compileRaw (Native.width 83)
def pkt (b : Bool) := b :: List.replicate 39 false
def dom : Language := {x | x=pkt false ∨ x=pkt true}
def field (_ : Bits) := 593
def budget : Polynomial ℕ := Polynomial.C 593
def key (x : Bits) := pair ((pairSnd (pairFst x)).take 64000) ((pairSnd x).take 593)
def realTest (b : Bool) (z : Bits) := ∃ C : RawCircuit, RawCircuit.decode? (pairFst z)=some C ∧
    Native.clears (P b).D (P b).w (P b).d (P b).cfg (P b).state C (pairSnd z)
def selector (p : Bits) := decide (p=pkt true)
def body : Language := {x | pairFst (pairFst x)∈dom ∧
  ((pairSnd x).length≠593 ∨ ((pairSnd (pairFst x)).length≤64000 ∧
    realTest (selector (pairFst (pairFst x))) (key x)))}

theorem pkt_length (b : Bool) : (pkt b).length=40 := by simp [pkt]
theorem legal (b : Bool) : pkt b∈dom := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem rules : Cross.Rows dom body field budget := by
  let p := fun x : Bits => pairFst (pairFst x)
  have fast : p∈FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have s := Middle.word_eq fast (constFn_mem_FP (pkt false))
  have t := Middle.word_eq fast (constFn_mem_FP (pkt true))
  have c := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have small := FPPred.le (UnaryFn.length c) (UnaryFn.const 64000)
  have n := UnaryFn.length pairSnd_mem_FP
  have r : FPPred (fun x => (pairSnd x).length=593) :=
    ((FPPred.le n (UnaryFn.const 593)).and
      (FPPred.le (UnaryFn.const 593) n)).of_iff (fun _ => le_antisymm_iff.symm)
  have k : key∈FP := mem_FP_pair (take_mem_FP c (UnaryFn.const 64000))
    (take_mem_FP pairSnd_mem_FP (UnaryFn.const 593))
  have bound : ∀ x, (key x).length≤128595 := by
    intro x
    rw [key,pair_length]
    have a := List.length_take_le 64000 (pairSnd (pairFst x))
    have b := List.length_take_le 593 (pairSnd x)
    omega
  have pass (b) := FPPred.of_bounded_key k bound (realTest b)
  have classify : FPPred (fun x => realTest (selector (p x)) (key x)) := by
    apply ((t.and (pass true)).or (t.not.and (pass false))).of_iff
    intro x
    by_cases e : p x=pkt true <;> simp [selector,e]
  refine ⟨((s.or t).and (r.not.or (small.and classify))).mem_P,
    fun _ => by simp [field,budget],?_,?_⟩
  · intro p c r h
    have ok := h.1
    rw [pairFst_pair,pairFst_pair] at ok
    exact ok
  · intro p c r v off
    simp only [body,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
    exact ⟨v,Or.inl off⟩

theorem link (b : Bool) :
    Bridge.Link dom body field (pkt b) (P b).D (P b).w (P b).d (P b).cfg (P b).state := by
  refine ⟨legal _,rfl,?_⟩
  intro C paid r hr
  rw [pkt_length] at paid
  have l : C.encode.length≤64000 := paid
  have n : r.length=593 := hr
  have f : selector (pkt b)=b := by cases b <;> decide
  simp only [body,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,legal,f,key,
    List.take_of_length_le l,List.take_of_length_le n.le,n,ne_eq,not_true_eq_false,
    false_or,true_and,l]
  change realTest b (pair C.encode r) ↔ _
  rw [realTest,pairFst_pair,pairSnd_pair,(RawCircuit.decode?_eq_some_iff_internal _ _).mpr rfl]
  simp [Native.clears]

theorem charge (flag : Bool) :
    (solo flag).WellFormed (Native.width (P false).w) ∧ (solo flag).encode.length≤40^3 ∧
    Native.invariantOfCode (k:=2) (P false).D (P false).w (solo flag)=
      Staged.protectedAt (P false) id (activation false) (S false flag) := by
  obtain ⟨wf,le,r⟩ := Groups.print (P:=P false) (F:=G flag) (vars_ok _)
    (Print.stageFits_always (P false).D (P false).w)
  refine ⟨wf,le.trans ?_,r⟩
  change Table.price 587 ((G flag).size+BoolFormula.tru.size+18)≤40^3
  cases flag <;> decide

def valid (b : Bool) (C : RawCircuit) :=
  ∀ r∈rows (P b), Native.clears (P b).D (P b).w (P b).d (P b).cfg (P b).state C r

theorem paid_iff (b : Bool) (C : RawCircuit) (len : C.encode.length≤40^3) :
    Pass bodyᶜ budget (pkt b) C.encode ↔ valid b C := by
  have h : C.encode.length≤(pkt b).length^3 := by rw [pkt_length];exact len
  rw [Cross.row_iff rules,and_iff_right (legal _)]
  exact forall_congr' fun r => forall_congr' fun l => (link b).row C h r l

theorem failure (flag : Bool) :
    (solo flag).encode.length≤(pkt false).length^3 ∧
    ¬Pass bodyᶜ budget (pkt false) (solo flag).encode := by
  obtain ⟨_,l,eq⟩ := charge flag
  rw [pkt_length,paid_iff _ _ l]
  refine ⟨l,fun ok => neither false flag ?_⟩
  intro r m
  have g := ok r m
  rw [Native.clears,eq] at g
  exact g

theorem issued :
    code.encode.length≤(pkt false).length^3 ∧
    Pass bodyᶜ budget (pkt false) code.encode ∧
    Original dom field body (pkt false) := by
  have h := (paid_iff _ _ passes_all.1.2).mpr passes_all.2
  have size : code.encode.length≤(pkt false).length^3 := by rw [pkt_length];exact passes_all.1.2
  exact ⟨size,h,(Cross.original rules _).mpr ⟨_,size,h⟩⟩

theorem returns :
    ∃ f∈FP, CorrectReduction bodyᶜ budget f ∧
      ∀ n (M : TM n), let D := Third.Cache.machine M
      (∀ flag, ∃ j, Cross.clears D (panel f (pkt false) (solo flag).encode) j) ∧
      (∀ b, ∃ j, let z := panel f (pkt b) code.encode
        Third.Wide.event D z j ∧ (Cross.clears D z j ↔ b=true)) := by
  obtain ⟨f,fast,red⟩ := reduce_bad _ (P_compl rules.poly) budget
  refine ⟨f,fast,red,fun n M => ?_⟩
  intro D
  constructor
  · intro flag
    have event := Third.Wide.cacheEvent M (panel f (pkt false) (solo flag).encode)
    exact ⟨_,(Cross.pointwise red event).2.2.1.mp (failure flag).2⟩
  · intro b
    have e := Third.Wide.cacheEvent M (panel f (pkt b) code.encode)
    have ok : Pass bodyᶜ budget (pkt b) code.encode ↔ b=false :=
      (paid_iff b _ passes_all.1.2).trans ((nontrivial.2.2 b).trans (reliable_iff b))
    refine ⟨_,e,(Cross.pointwise red e).2.2.1.symm.trans ?_⟩
    rw [ok];cases b <;> decide

end
end CoastlineQ.Quant.PairDemo
#print axioms CoastlineQ.Quant.PairDemo.rules
#print axioms CoastlineQ.Quant.PairDemo.link
#print axioms CoastlineQ.Quant.PairDemo.issued
#print axioms CoastlineQ.Quant.PairDemo.returns
