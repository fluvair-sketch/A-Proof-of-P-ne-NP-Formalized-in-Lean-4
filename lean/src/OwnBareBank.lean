import OwnBareGuard
import OwnBareBlocks
import OwnNeedlePanel

/-! Add a single control predicate to the common wires. It is
evaluated when the code carries no selected position. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Bus
open Slice.Bank (upper lower Ready)
open scoped Classical
noncomputable section

def cost (D : TMDesc) := 2*2^D.w+3*(Anchor.states D).length+20

variable (P : Packet) (Q : P.D.toTM.Q → Prop) (b : ℕ) (C : RawCircuit)

def guards (D : RawCircuit) := Has (Bus.panel P.D P.w) D (fun x => Q x.m.state)

theorem prepare (l : b≤P.w) (fit : P.D.w<P.w) (wf : C.WellFormed (width P.w)) :
    ∃ D, Ready P b C D ∧ guards P Q D ∧ D.length≤C.length+cost P.D*(P.w+2^b+1) := by
  obtain ⟨U,pins,fee⟩ := Slice.Bank.prepare P b l C wf
  obtain ⟨B,h,table⟩ := Bus.buy pins.top (Bus.state pins.top fit) (2^P.D.w)
  have seen (q : P.D.toTM.Q) : Has (Bus.panel P.D P.w) B (fun x => x.m.state=q) :=
    (table q.val (Nat.le_of_lt_succ q.isLt)).change (fun _ => Fin.ext_iff.symm)
  have all := Bus.all (P:=fun q (x : Reading P.D P.w) => x.m.state=q → Q q)
    (Anchor.states P.D) (fun q _ => (seen q).calc.imp (Bus.constant _ _ (Q q)))
  obtain ⟨D,k,v⟩ := all.make h.top
  have pass := h.trans k
  refine ⟨D,⟨k.top,fun j m => pass.keep (pins.equal j m),fun j m => pass.keep (pins.high j m),
    fun j m => pass.keep (pins.low j m)⟩,?_,?_⟩
  · apply v.change
    intro x
    exact ⟨fun f => f x.m.state (by simp [Anchor.states]) rfl, fun a _ _ e => e ▸ a⟩
  have raw := pass.fee
  let a := 2*2^P.D.w+3*(Anchor.states P.D).length
  have pad : a≤a*(P.w+2^b+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change D.length≤C.length+(a+20)*(P.w+2^b+1)
  rw [Nat.add_mul]
  unfold a at *
  have pos := Nat.two_pow_pos b
  omega

variable {X : Type}

def selected (b : ℕ) (T k : ℕ) := 0<T ∧ T/2^b=k

theorem tail (S : Inputs X) (f : X → Reading P.D P.w) (time : X → ℕ)
    (bound : ∀ x, time x<2^(b+b))
    (equal : ∀ k<2^b, Has S [] (fun x => (f x).t/2^b=k))
    (high : ∀ k<2^b, Has S [] (fun x => upper P b C k (f x)))
    (present : ∀ k<2^b, Has S [] (fun x => selected b (time x) k))
    (low : ∀ k<2^b, Has S [] (fun x => selected b (time x) k ∧ lower P b (time x%2^b) (f x)))
    (guard : Has S [] (fun x => Q (f x).m.state)) :
    ∃ E : RawCircuit, E.WellFormed S.w ∧ E.length≤7*(2^b+1) ∧
      ∀ x, (Binary.observe E (S.bits x)=true ↔
        if time x=0 then Q (f x).m.state else
          inv P C (f x).t (f x).m (f x).a (f x).v=true ∧ (f x).t≤time x ∧
            ¬((f x).t=time x ∧ (f x).a=Slice.heads (f x).m)) := by
  let test := fun k x => selected b (time x) k →
    upper P b C k (f x) ∧ ((f x).t/2^b=k → selected b (time x) k ∧ lower P b (time x%2^b) (f x))
  have branch (k : ℕ) (h : k<2^b) : Calc S [] 3 (test k) :=
    (present k h).calc.imp ((high k h).calc.and ((equal k h).calc.imp (low k h).calc))
  have all := Bus.all (P:=test) (List.range (2^b)) (fun k h => branch k (List.mem_range.mp h))
  have empty := Bus.all (P:=fun k x => ¬selected b (time x) k)
    (List.range (2^b)) (fun k h => (present k (List.mem_range.mp h)).calc.neg)
  obtain ⟨D,more,ans⟩ := (all.and (empty.imp guard.calc)).make (Bus.initial S)
  obtain ⟨E,ok,n,read⟩ := Bus.output more.top ans
  refine ⟨E,ok,?_,fun x => ?_⟩
  · have cost := more.fee
    rw [List.length_range,List.length_nil] at cost
    omega
  rw [Binary.observe,read,Option.getD_some]
  refine (show ∀ {p : Prop} {a : Decidable p}, @decide p a=true ↔ p from
    fun {_ _} => decide_eq_true_iff).trans ?_
  simp only [List.mem_range,test]
  by_cases eq : time x=0
  · simp [eq,selected]
  rw [ite_eq_right eq,←Slice.Bank.split P b C (f x) (time x)]
  have q := Slice.Bank.quotient b (bound x)
  have pick : selected b (time x) (time x/2^b) := ⟨Nat.pos_of_ne_zero eq,rfl⟩
  constructor
  · rintro ⟨all,_⟩
    have act := all _ q pick
    exact ⟨act.1,fun h => (act.2 h).2⟩
  rintro ⟨a,h⟩
  refine ⟨?_,fun none => (none _ q pick).elim⟩
  rintro k _ ⟨_,rfl⟩
  exact ⟨a,fun e => ⟨pick,h e⟩⟩

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.prepare
#print axioms CoastlineQ.Own.Bare.tail
