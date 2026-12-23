import DuoInput

/-! Fix the entire unary invoice, not just the number of gates.
Complementary constants change truth tables without changing
the references to absolute input or auxiliary wires. -/
namespace KnotRoundTrip.Next.Shore.Duo
open Complexity Complexity.SAT BarrierRoundTrip
open Chambers.Geo (Space cube unit corner line along)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {d e : Bool} {a : TotalAssignment} {s z : Bits} 

open BoolFormula (var tru fls neg conj disj)
open Pick (bit atom piece payload permit checkList stream)
variable {p q x y : BoolFormula}
def EqualFee (p q : BoolFormula) :=
  p.size=q.size ∧ ∀ W, (payload W p).length=(payload W q).length
theorem self (x : BoolFormula) : EqualFee x x := ⟨rfl,fun _ => rfl⟩

theorem fee_and (g : EqualFee p q) (h : EqualFee x y) : EqualFee (conj p x) (conj q y) := by
  refine ⟨by simp only [BoolFormula.size,g.1,h.1],fun W => ?_⟩
  have t := g.2 W
  have u := h.2 (W+q.size)
  simp only [payload,BoolFormula.compileRaw,List.flatMap_append,List.flatMap_singleton,
    List.length_append,BoolFormula.rawOutputWire,g.1,h.1] at t u ⊢
  rw [t,u]
theorem fee_or (g : EqualFee p q) (h : EqualFee x y) : EqualFee (disj p x) (disj q y) := by
  refine ⟨by simp only [BoolFormula.size,g.1,h.1],fun W => ?_⟩
  have t := g.2 W
  have u := h.2 (W+q.size)
  simp only [payload,BoolFormula.compileRaw,List.flatMap_append,List.flatMap_singleton,
    List.length_append,BoolFormula.rawOutputWire,g.1,h.1] at t u ⊢
  rw [t,u]
theorem fee_bit (a b : Bool) : EqualFee (bit a) (bit b) := by
  cases a <;> cases b <;> exact ⟨rfl,fun _ => rfl⟩
theorem fee_atom {a b : Lit} (h : a.var=b.var) : EqualFee (atom a) (atom b) := by
  rw [atom,atom,h]
  exact fee_or (fee_and (self _) (fee_bit _ _)) (fee_and (self _) (fee_bit _ _))

theorem blocks (j : ℕ) :
    EqualFee (piece (stream (word true) j)) (piece (stream (word false) j)) := by
  cases j with
  | zero =>
    exact fee_or (fee_atom rfl) (fee_or (fee_atom rfl) (fee_atom rfl))
  | succ j =>
    have h : Pick.step (word true)=Pick.step (word false) := by
      let t := [[Lit.pos 0,Lit.negVar 2,Lit.negVar 1]]
      exact (Pick.loaded (Lit.negVar 0) (Lit.pos 2) ⟨true,1⟩ t).2.trans
        (Pick.loaded (Lit.negVar 0) (Lit.pos 2) ⟨false,1⟩ t).2.symm
    simp only [stream,Function.iterate_succ_apply,h]
    exact self _

theorem charged (n : ℕ) :
    EqualFee (checkList (stream (word true)) n) (checkList (stream (word false)) n) := by
  induction n with
  | zero => exact self _
  | succ n ih => rw [checkList,checkList];exact fee_and ih (blocks _)
theorem printed (g : EqualFee p q) (w : ℕ) :
    (Pick.write w p).encode.length=(Pick.write w q).encode.length := by
  have f : EqualFee (permit w p) (permit w q) := fee_and (fee_or g (self _)) (self _)
  simp only [Pick.write,CircuitCode.RawCircuit.encode,List.length_append,
    BoolFormula.length_compileRaw,f.1]
  exact congrArg (_+·) (f.2 _)
theorem same_bill :
    (Pick.candidate (word true)).length=(Pick.candidate (word false)).length := by
  unfold Pick.candidate Pick.circuit
  rw [length,length]
  exact printed (charged _) _

end
end KnotRoundTrip.Next.Shore.Duo
