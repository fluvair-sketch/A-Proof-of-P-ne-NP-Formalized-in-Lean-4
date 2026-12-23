import PickWriter

/-! No advice is used. A single polynomial-time printer emits the gates
of every candidate on valid and malformed input words. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {a : BoolFormula} {x y r : Bits} {φ : CNF}

variable {f : Bits → ℕ → Block} {u : Bits → ℕ}

theorem signs {p : Bits → Lit} (i : UnaryFn (fun x => (p x).var))
    (s : FPPred (fun x => (p x).sign=true)) : Written (fun x => atom (p x)) := by
  have a := word (i.add (UnaryFn.const 1))
  have b : Written (fun x => bit (!(p x).sign)) :=
    constant (s.not.of_iff (fun x => by simp))
  exact (a.both (constant s)).either (a.flip.both b)
theorem item {z : Bits → Bits} (g : z∈FP) : Written (fun x => atom (literal (z x))) := by
  have p := mem_FP_comp g pairFst_mem_FP
  exact signs ((UnaryFn.length p).sub (UnaryFn.const 1)) (FPPred.getBit p (UnaryFn.const 0))
theorem head {z : Bits → Bits} (g : z∈FP) : Written (fun x => atom (nextBlock (z x)).first) := by
  have q : FPPred (fun x => z x=[]) := BarrierRoundTrip.Board.eq_fp g (constFn_mem_FP [])
  have l := item g
  refine ⟨(UnaryFn.const 8).of_eq fun x => (atom_size _).symm,fun {w} b => ?_⟩
  have e := signs (p:=fun _ => Lit.pos 0) (UnaryFn.const 0) (FPPred.const _)
  refine mem_FP_of_eq (q.ite_mem_FP (e.emit b) (l.emit b)) ?_
  intro x
  by_cases d : z x=[] <;> simp [d,nextBlock]
theorem cell {z : Bits → Bits} (g : z∈FP) : Written (fun x => piece (nextBlock (z x))) := by
  have h := mem_FP_comp g pairSnd_mem_FP
  exact (head g).either ((item h).either (item (mem_FP_comp h pairSnd_mem_FP)))
theorem scan : Written (fun x => piece (stream (pairFst x) (pairSnd x).length)) := by
  have g : step∈FP := drop_mem_FP
    (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP) (UnaryFn.const 2)
  exact cell (iterate_mem_FP_of_step_le g pairFst_mem_FP pairSnd_mem_FP 0
    (fun x j _ => by rw [Function.iterate_succ_apply'];exact size_step _))

def emitPiece (w j : ℕ) (s : Block) :=
  payload (w+(1+27*j)) (piece s) ++
  RawGate.encode ⟨.and,w+(1+27*j)-1,w+(1+27*j)+26-1,false,false⟩

theorem flat (w : ℕ) (f : ℕ → Block) (n : ℕ) :
    payload w (checkList f n)=payload w tru ++
       (List.range n).flatMap fun j => emitPiece w j (f j) := by
  induction n with
  | zero => simp [checkList]
  | succ n ih =>
    rw [checkList]
    simp only [payload,BoolFormula.compileRaw,List.flatMap_append,List.flatMap_singleton,
      BoolFormula.rawOutputWire,length,piece_size,List.range_succ,emitPiece] at *
    rw [ih,List.append_assoc]

theorem all (q : Written (fun x => piece (f (pairFst x) (pairSnd x).length)))
    (t : UnaryFn u) : Written (fun x => checkList (f x) (u x)) := by
  refine ⟨((UnaryFn.const 1).add ((UnaryFn.const 27).mul t)).of_eq
    (fun x => (length _ _).symm),fun {w} b => ?_⟩
  have count := (UnaryFn.const 1).add ((UnaryFn.const 27).mul UnaryFn.index)
  have a := b.lift.add count
  have e : (fun x => emitPiece (w (pairFst x)) (pairSnd x).length
      (f (pairFst x) (pairSnd x).length))∈FP :=
    Cobham.appendFn_mem_FP (q.emit a) (gate_print .and false false
      (a.sub (UnaryFn.const 1)) ((a.add (UnaryFn.const 26)).sub (UnaryFn.const 1)))
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP (payload 0 tru))
    (flatMap_range_mem_FP e t.mem_FP)) ?_
  intro x
  rw [flat]
  simp only [List.length_replicate,pairFst_pair,pairSnd_pair]
  rfl

end
end KnotRoundTrip.Next.Shore.Pick
