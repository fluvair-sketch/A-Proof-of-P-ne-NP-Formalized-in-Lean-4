import CubeMaskShift

/-! A uniform polynomial printer with no packet-dependent advice. The
finite state disjunction depends only on one fixed source machine. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.TM Complexity.SAT Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Shore.Pick (Written Block atom piece nextBlock stream checkList)
open BoolFormula (var neg conj disj)
open scoped Classical
noncomputable section
variable {w : ℕ} {D : TMDesc} {Q : D.toTM.Q → Prop} {x : W}
variable {Z : W → ℕ} {U : W → W}

theorem item (u : UnaryFn Z) (g : U∈FP) :
    Written (fun x => atom (shift (Z x) (Shore.Pick.literal (U x)))) := by
  have p := mem_FP_comp g pairFst_mem_FP
  exact Shore.Pick.signs (p:=fun x => shift (Z x) (Shore.Pick.literal (U x)))
    (((UnaryFn.const 5).mul u).add ((UnaryFn.length p).sub (UnaryFn.const 1)))
    (FPPred.getBit p (UnaryFn.const 0))

theorem first (u : UnaryFn Z) (g : U∈FP) :
    Written (fun x => atom (shift (Z x) (nextBlock (U x)).first)) := by
  have q : FPPred (fun x => U x=[]) := BarrierRoundTrip.Board.eq_fp g (constFn_mem_FP [])
  have l := item u g
  refine ⟨(UnaryFn.const 8).of_eq fun x => (Shore.Pick.atom_size _).symm,fun {w} b => ?_⟩
  have e := Shore.Pick.signs (p:=fun x => shift (Z x) (Lit.pos 0))
    (((UnaryFn.const 5).mul u).add (UnaryFn.const 0)) (FPPred.const True |>.of_iff (fun _ => by simp [shift,Lit.pos]))
  refine mem_FP_of_eq (q.ite_mem_FP (e.emit b) (l.emit b)) ?_
  intro x
  by_cases d : U x=[] <;> simp [d,nextBlock]

theorem print_formula (u : UnaryFn Z) : Written (fun x => form (Z x) x) := by
  have g : Shore.Pick.step∈FP := drop_mem_FP
    (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP) (UnaryFn.const 2)
  have s := iterate_mem_FP_of_step_le g pairFst_mem_FP pairSnd_mem_FP 0
    (fun x j _ => by rw [Function.iterate_succ_apply'];exact Shore.Pick.size_step _)
  have a := mem_FP_comp s pairSnd_mem_FP
  have printed := (first u.lift s).either ((item u.lift a).either
    (item u.lift (mem_FP_comp a pairSnd_mem_FP)))
  exact Shore.Pick.all (f:=fun x => relocated (Z x) x) printed (UnaryFn.length id_mem_FP)

def fire (w : ℕ) (x : W) :=
  conj (neg (var (5*w))) (conj (var (Wire.offset w)) (form w x))

def guard (D : TMDesc) (Q : D.toTM.Q → Prop) (w : ℕ) (x : W) :=
  conj (control D w Q) (neg (fire w x))

def raw (D : TMDesc) (Q : D.toTM.Q → Prop) (w : ℕ) (x : W) :=
  (guard D Q w x).compileRaw (width w)

theorem printer (D : TMDesc) (Q : D.toTM.Q → Prop) (u : UnaryFn Z) :
    (fun x => (raw D Q (Z x) x).encode)∈FP := by
  have w := (UnaryFn.const 5).mul u
  have f := (Shore.Pick.word w).flip.both
    ((Shore.Pick.word (w.add (u.add (UnaryFn.const 1)))).both (print_formula u))
  have r : Written (fun x => guard D Q (Z x) x) :=
    (print_state D (fixed D Q) u).both f.flip
  have input : UnaryFn (fun x => width (Z x)) :=
    ((UnaryFn.const 7).mul u).add (UnaryFn.const 6)
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP (Shore.Pick.nat_print r.cost)
    (r.emit input)) fun x => by
      simp only [raw,RawCircuit.encode,BoolFormula.length_compileRaw,Shore.Pick.payload]

end
end KnotRoundTrip.Next.Saturation.Mask
