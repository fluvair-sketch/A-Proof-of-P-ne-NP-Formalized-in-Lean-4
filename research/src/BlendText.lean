import BlendPrice

/-! Two independent streams of three-literal clauses are printed
by the same pair of uniform programs. False and true flags differ
only in the signs of the two designated constant gates. -/
namespace KnotRoundTrip.Next.Shore.Blend
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant (Packet)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Pick (desc page arity)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF} {C : RawCircuit}
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open Pick (checkList clockBit reading satisfies bit stream)
variable {f g : ℕ → Pick.Block} {a d : BoolFormula} {l h : Bool}

open Pick (Written)
variable {F G : Bits → BoolFormula} {X Z : Bits → Bits} {W : Bits → ℕ}

theorem code (t : Written F) (u : UnaryFn W) :
    (fun x => ((F x).compileRaw (W x)).encode)∈FP := by
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (Pick.nat_print t.cost) (t.emit u)) ?_
  intro x
  simp only [RawCircuit.encode,BoolFormula.length_compileRaw,Pick.payload]

theorem header (p : Written F) (q : Written G) (u : UnaryFn W) :
    Written (fun x => guards (W x) (F x) (G x)) := by
  have A := Pick.word ((UnaryFn.const 5).mul u)
  have B := Pick.word (((UnaryFn.const 6).mul u).add (UnaryFn.const 1))
  have t := (UnaryFn.const 2).mul u
  exact (Pick.word (t.sub (UnaryFn.const 1))).flip.both
    ((Pick.word (t.sub (UnaryFn.const 2))).flip.either
      (((A.flip.both B).both p).either ((A.both B.flip).both q)))

theorem along (a : X∈FP) (t : UnaryFn W) (b : Bool) :
    Written (fun x => arm (stream (X x)) (W x) b) := by
  have e : Written (fun _ : Bits => bit b) := by
    refine ⟨(UnaryFn.const 1).of_eq (fun _ => (Pick.bit_size b).symm),fun {w} h => ?_⟩
    cases b
    · exact constFn_mem_FP (RawGate.constant 0 false).encode
    exact constFn_mem_FP (RawGate.constant 0 true).encode
  have step : Pick.step∈FP := drop_mem_FP
    (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP) (UnaryFn.const 2)
  have u := iterate_mem_FP_of_step_le step (mem_FP_comp pairFst_mem_FP a) pairSnd_mem_FP 0
    (fun x j _ => by rw [Function.iterate_succ_apply'];exact Pick.size_step _)
  have aux : Written (fun x => Pick.piece (stream (X (pairFst x)) (pairSnd x).length)) :=
    Pick.cell u
  exact e.both (Pick.all (f:=fun x => stream (X x)) aux t)

theorem fast (a : X∈FP) (b : Z∈FP) (t : UnaryFn W) (l h : Bool) :
    (fun x => (circuit (stream (X x)) (stream (Z x)) (W x) l h).encode)∈FP := by
  have c : UnaryFn (fun x => arity (W x)) :=
    (Pick.clock.comp t.mem_FP).of_eq (fun x => by simp)
  exact code (header (along a t l) (along b t h) c)
    (((UnaryFn.const 7).mul c).add (UnaryFn.const 6))

end
end KnotRoundTrip.Next.Shore.Blend
