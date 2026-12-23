import PickFormula

/-! Printing an unbounded number of gates uses uniform FP operations
on bit strings. This file covers composition and absolute wire numbers. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {a : BoolFormula} {x y r : Bits} {φ : CNF}

def payload (w : ℕ) (a : BoolFormula) := (a.compileRaw w).flatMap RawGate.encode
structure Written (F : Bits → BoolFormula) : Prop where
  cost : UnaryFn (fun x => (F x).size)
  emit : ∀ {w : Bits → ℕ}, UnaryFn w → (fun x => payload (w x) (F x))∈FP
variable {F G : Bits → BoolFormula} {U V : Bits → ℕ}
theorem nat_print (u : UnaryFn U) : (fun x => NatCode.encode (U x))∈FP :=
  Cobham.appendFn_mem_FP u.mem_FP (constFn_mem_FP [false])
theorem gate_print (op : AndOrOp) (a b : Bool) (u : UnaryFn U) (v : UnaryFn V) :
    (fun x => RawGate.encode ⟨op,U x,V x,a,b⟩)∈FP := by
  cases op
  · exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
      (constFn_mem_FP [true,a,b]) (nat_print u)) (nat_print v)
  · exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
      (constFn_mem_FP [false,a,b]) (nat_print u)) (nat_print v)

theorem Written.out (p : Written F) (u : UnaryFn U) :
    UnaryFn (fun x => BoolFormula.rawOutputWire (U x) (F x)) :=
  (u.add p.cost).sub (UnaryFn.const 1)

theorem word (u : UnaryFn U) : Written (fun x => var (U x)) := by
  refine ⟨UnaryFn.const 1,fun {_} _ => ?_⟩
  exact mem_FP_of_eq (gate_print .and false false u u) (fun x => by
    simp only [payload,BoolFormula.compileRaw,List.flatMap_singleton];rfl)
theorem constant {p : Bits → Bool} (e : FPPred (fun x => p x=true)) :
    Written (fun x => bit (p x)) := by
  refine ⟨(UnaryFn.const 1).of_eq fun x => (bit_size _).symm,fun {w} _ => ?_⟩
  have a := e.ite_mem_FP (constFn_mem_FP (RawGate.constant 0 true).encode)
    (constFn_mem_FP (RawGate.constant 0 false).encode)
  exact mem_FP_of_eq a fun x => by cases h : p x <;> simp [payload,bit,BoolFormula.compileRaw]

theorem Written.flip (p : Written F) : Written (fun x => neg (F x)) := by
  refine ⟨p.cost.add (UnaryFn.const 1),fun {w} u => ?_⟩
  have a := gate_print .and true true (p.out u) (p.out u)
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP (p.emit u) a) fun x => by
    simp only [payload,BoolFormula.compileRaw,List.flatMap_append,List.flatMap_singleton];rfl

def join (op : AndOrOp) : BoolFormula → BoolFormula → BoolFormula :=
  match op with | .and => conj | .or => disj
theorem Written.together (op : AndOrOp) (p : Written F) (q : Written G) :
    Written (fun x => join op (F x) (G x)) := by
  refine ⟨?_,fun {w} u => ?_⟩
  · cases op <;> exact (p.cost.add q.cost).add (UnaryFn.const 1)
  have v := u.add p.cost
  have a := gate_print op false false (p.out u) (q.out v)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (p.emit u) (Cobham.appendFn_mem_FP (q.emit v) a)) ?_
  intro x
  cases op <;> simp only [join,payload,BoolFormula.compileRaw,List.flatMap_append,
    List.flatMap_singleton]
theorem Written.both (p : Written F) (q : Written G) : Written (fun x => conj (F x) (G x)) :=
  p.together .and q
theorem Written.either (p : Written F) (q : Written G) : Written (fun x => disj (F x) (G x)) :=
  p.together .or q
theorem Written.permitted (p : Written F) (u : UnaryFn U) :
    Written (fun x => permit (U x) (F x)) := by
  have k := (UnaryFn.const 2).mul u
  exact (p.either (word (k.sub (UnaryFn.const 1))).flip).both
    (word (k.sub (UnaryFn.const 2))).flip
theorem Written.code (p : Written F) (u : UnaryFn U) :
    (fun x => (write (U x) (F x)).encode)∈FP := by
  have r := p.permitted u
  have g := ((UnaryFn.const 7).mul u).add (UnaryFn.const 6)
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP (nat_print r.cost) (r.emit g)) fun x => by
    simp only [write,RawCircuit.encode,BoolFormula.length_compileRaw,payload,Coast.Native.width]

end
end KnotRoundTrip.Next.Shore.Pick
