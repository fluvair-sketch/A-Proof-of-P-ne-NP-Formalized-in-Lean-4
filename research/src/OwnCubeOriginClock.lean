import OwnCubeOriginBudget
import OwnShort

/-! A second mask transfers a WORK/WORK omission. Up to and
including step u it removes only (work i, work j). From the next
step on it removes every ordered pair beginning with work i.
The cutoff and both full physical addresses are charged. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open Bus (Calc)
variable {P : Packet} {i j u : ℕ} {C G : RawCircuit}

def gate (i j u t : ℕ) (a : Addr) :=
  a 0≠.work i ∨ (t≤u ∧ a 1≠.work j)

def Dynamic (P : Packet) (C G : RawCircuit) (i j u : ℕ) :=
  ∀ t m a v, NativeFits P.w t m a →
    (inv P G t m a v=true ↔ inv P C t m a v=true ∧ gate i j u t a)

private theorem work_at (P : Packet) (s : Fin 2) (n : ℕ) :
    Calc (Bus.panel P.D P.w) [] (8*(P.w+1)+2) (fun x => x.a s=.work n) := by
  have top := Bus.initial (Bus.panel P.D P.w)
  have tag := (Bus.side (D:=P.D) (w:=P.w) s top).calc.neg
  have field := Bus.number (D:=P.D) (w:=P.w) s top
  have eq := Bus.low_eq field le_rfl n
  apply (tag.and eq).adjust (by omega)
  intro x
  rw [Nat.mod_eq_of_lt (field.fit x)]
  unfold Bus.addrNo
  cases x.a s <;> simp [Bus.isOut,index]

private theorem condition (P : Packet) (i j u : ℕ) :
    Calc (Bus.panel P.D P.w) [] (34*(P.w+1)) (fun x => gate i j u x.t x.a) := by
  have clk := Bus.below (Bus.time (D:=P.D) (w:=P.w) (Bus.initial (Bus.panel P.D P.w))) (u+1)
  apply ((work_at P 0 i).neg.or (clk.and (work_at P 1 j).neg)).adjust (by omega)
  intro x
  simp only [gate,Bus.first,Nat.lt_succ_iff,ne_eq]

theorem compile (P : Packet) (C : RawCircuit) (wf : C.WellFormed (width P.w)) (i j u : ℕ) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧ G.length≤C.length+40*(P.w+1) ∧
      Dynamic P C G i j u := by
  obtain ⟨D,d,h⟩ := (condition P i j u).make (Bus.initial (Bus.panel P.D P.w))
  obtain ⟨E,e,_,read⟩ := Bus.output d.top h
  obtain ⟨G,g,price,test⟩ := merge (P:=P) wf e
  have cost : D.length≤34*(P.w+1) := by simpa using d.fee
  refine ⟨G,g,by omega,fun t m b v ok => ?_⟩
  rw [test,NativeJoin.meet,Bool.and_eq_true]
  apply and_congr Iff.rfl
  let x : Bus.Reading P.D P.w := ⟨t,m,b,v,ok⟩
  change (E.eval? ((Bus.panel P.D P.w).bits x)).getD false=true ↔ _
  rw [read x,Option.getD_some]
  exact (show ∀ {p : Prop} {d : Decidable p}, @decide p d=true ↔ p from
    fun {_ _} => decide_eq_true_iff)

theorem Dynamic.extend (s : Dynamic P C G i j u) {a : Addr} {t : ℕ}
    (time : t<2^P.w) (fit : ∀ k, addressAtMost (2^P.w-1) (a k))
    (m : Meta P.D.toTM.Q) (y : Ink) :
    inv P G t m a y=true ↔ inv P C t m a y=true ∧ gate i j u t a := by
  have low (n) : Stop.clip P.w n<2^P.w :=
    (Stop.clipBound _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have eq := Stop.sameQuery P.D P.w t m a y
  rw [show Stop.clip P.w t=t from Nat.fromBits_toBits time] at eq
  have same (D : RawCircuit) : inv P D t (Stop.project P.w m) a y=inv P D t m a y :=
    congrArg (Binary.observe D) eq
  rw [←same G,←same C]
  exact s _ _ _ _ ⟨time,low _,low _,low _,fit⟩

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.compile
#print axioms CoastlineQ.Own.Cube.OriginCut.Dynamic.extend
