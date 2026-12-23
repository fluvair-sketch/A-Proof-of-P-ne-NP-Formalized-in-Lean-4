import OwnSliceBilling
import OwnSliceOriginal
import OwnSliceReturn

/-! Fix the address pair of a future configuration, then remove
that same pair at EVERY clock value. The filter depends only on
the two physical addresses. It has no time test. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open Bus (Field Calc Digit)
variable {X : Type} {S : Bus.Inputs X} {D : RawCircuit} {w : ℕ} {f : X → ℕ}

private theorem match_value (a : Field S D w f) (v : ℕ) (small : v<2^w) :
    Calc S D (2*w+1) (fun x => f x=v) := by
  have bit (i : ℕ) (hi : i<w) : Calc S D 1 (fun x => Digit f i x ↔ v/2^i%2=1) := by
    apply (Bus.choose (a.reads i hi) (decide (v/2^i%2=1))).adjust le_rfl
    intro x
    rw [decide_eq_decide]
  apply (Bus.all (P:=fun i x => Digit f i x ↔ v/2^i%2=1) (List.range w)
    (fun i h => bit i (List.mem_range.mp h))).adjust (by rw [List.length_range])
  intro x
  refine ⟨fun now => ?_,fun e i _ => by simp only [Digit,e]⟩
  suffices Nat.toBits w (f x)=Nat.toBits w v by
    rw [←Nat.fromBits_toBits (a.fit x),this,Nat.fromBits_toBits small]
  apply List.ext_getElem?
  intro i
  by_cases inside : i<w
  · have b : w-1-i<w := by omega
    have read (n) := Bus.digit n b
    simp only [show w-1-(w-1-i)=i by omega] at read
    rw [read,read]
    exact congrArg some (Bus.same_decision (now _ (List.mem_range.mpr b)))
  simp [List.getElem?_eq_none (show (Nat.toBits w (f x)).length ≤ i by
    rw [Nat.length_toBits];omega),List.getElem?_eq_none (show (Nat.toBits w v).length ≤ i by
    rw [Nat.length_toBits];omega)]

private theorem equality_at (P : Packet) (i : Fin 2) (v : Writable) (fit : index v<2^P.w) :
    Calc (Bus.panel P.D P.w) [] (2*P.w+3) (fun x => x.a i=v) := by
  have top := Bus.initial (Bus.panel P.D P.w)
  have tag := Bus.choose (Bus.side (D:=P.D) (w:=P.w) i top) (Bus.isOut v)
  have eq := match_value (Bus.number (D:=P.D) (w:=P.w) i top) (index v) fit
  apply (tag.and eq).adjust (by omega)
  intro x
  unfold Bus.addrNo
  cases x.a i <;> cases v <;> simp [Bus.isOut,index]

private theorem reject_pair (P : Packet) (a : Addr) (fit : ∀ i, index (a i)<2^P.w) :
    Calc (Bus.panel P.D P.w) [] (4*P.w+8) (fun x => x.a≠a) := by
  apply ((equality_at P 0 _ (fit 0)).and (equality_at P 1 _ (fit 1))).neg.adjust (by omega)
  intro x
  refine not_congr ⟨fun h => ?_,fun eq => ⟨congrFun eq _,congrFun eq _⟩⟩
  funext i
  fin_cases i
  · exact h.1
  exact h.2

def Static (P : Packet) (C G : RawCircuit) (a : Addr) :=
  ∀ t m b v, NativeFits P.w t m b →
    (inv P G t m b v=true ↔ inv P C t m b v=true ∧ b≠a)

theorem mask (P : Packet) (C : RawCircuit) (wf : C.WellFormed (width P.w)) (a : Addr) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧ G.length≤C.length+11*(P.w+1) ∧ Static P C G a := by
  by_cases fit : ∀ i, index (a i)<2^P.w
  · obtain ⟨D,d,h⟩ := (reject_pair P a fit).make (Bus.initial (Bus.panel P.D P.w))
    obtain ⟨E,e,_,read⟩ := Bus.output d.top h
    obtain ⟨G,g,price,test⟩ := merge (P:=P) wf e
    have cost : D.length≤4*P.w+8 := by simpa using d.fee
    refine ⟨G,g,by omega,fun t m b v ok => ?_⟩
    rw [test,NativeJoin.meet,Bool.and_eq_true]
    apply and_congr Iff.rfl
    let x : Bus.Reading P.D P.w := ⟨t,m,b,v,ok⟩
    change (E.eval? ((Bus.panel P.D P.w).bits x)).getD false=true ↔ _
    rw [read x,Option.getD_some]
    exact (show ∀ {p : Prop} {d : Decidable p}, @decide p d=true ↔ p from
      fun {_ _} => decide_eq_true_iff)
  refine ⟨C,wf,Nat.le_add_right ..,fun t m b v ok => ?_⟩
  have ne : b≠a := by
    rintro rfl
    apply fit
    intro i
    have lo := ok.2.2.2.2 i
    have pos := Nat.two_pow_pos P.w
    cases h : b i <;> rw [h] at lo <;> simp only [addressAtMost,index] at lo ⊢ <;> omega
  exact (and_iff_left ne).symm

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.mask
