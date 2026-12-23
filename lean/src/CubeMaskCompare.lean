import CubeMaskHard

/-! A uniform linear-size equality of two address fields, implemented
in the original Boolean-formula compiler. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.SAT Complexity.CircuitCode BoolFormula
open Shore.Pick (Written payload gate_print)
open scoped Classical
noncomputable section
variable {i j n k : ℕ} {x y : W} {I J T : W → ℕ}

def bitEq (i j : ℕ) := disj (conj (var i) (var j)) (conj (neg (var i)) (neg (var j)))
def eqBits (i j : ℕ) : ℕ → BoolFormula
  | 0 => tru
  | n+1 => conj (eqBits i j n) (bitEq (i+n) (j+n))

@[simp] theorem one_cost (i j : ℕ) : (bitEq i j).size=9 := rfl
@[simp] theorem eq_cost (i j n : ℕ) : (eqBits i j n).size=1+10*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eqBits,BoolFormula.size,one_cost,ih];omega

theorem eq_shape (h : k∈(eqBits i j n).vars) : k < i+n ∨ k<j+n := by
  induction n with
  | zero => simp [eqBits,BoolFormula.vars] at h
  | succ n ih =>
    simp only [eqBits,bitEq,BoolFormula.vars,Finset.mem_union,Finset.mem_singleton] at h
    by_cases u : k∈(eqBits i j n).vars
    · have := ih u;omega
    rcases h.resolve_left u with (rfl|rfl)|(rfl|rfl) <;> omega

theorem eval_bit (r : ℕ → Bool) (i j : ℕ) :
    (bitEq i j).eval r=true ↔ r i=r j := by
  simp only [bitEq,BoolFormula.eval]
  cases r i <;> cases r j <;> decide

theorem eval_many (r : ℕ → Bool) (i j n : ℕ) :
    (eqBits i j n).eval r=true ↔ ∀ k<n, r (i+k)=r (j+k) := by
  induction n with
  | zero => simp [eqBits,BoolFormula.eval]
  | succ n ih =>
    rw [eqBits,BoolFormula.eval,Bool.and_eq_true,ih,eval_bit]
    refine ⟨fun h k v => ?_,fun h => ⟨fun k t => h k (by omega),h n (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp v with t|rfl
    · exact h.1 _ t
    exact h.2

theorem bits (h : (∀ k<n, ((Nat.toBits n i)[k]?).getD false=
    ((Nat.toBits n j)[k]?).getD false)) (left : i<2^n) (right : j<2^n) : i=j := by
  apply Coast.Native.faithful left right
  apply List.ext_getElem
  · simp [Nat.length_toBits]
  intro a u v
  have g := h a (u.trans_eq (Nat.length_toBits _ _))
  rwa [List.getElem?_eq_getElem u,List.getElem?_eq_getElem v,Option.getD_some,Option.getD_some] at g

def emit (w i j k : ℕ) :=
  payload (w+(1+10*k)) (bitEq (i+k) (j+k)) ++
  RawGate.encode ⟨.and,w+(1+10*k)-1,w+(1+10*k)+9-1,false,false⟩

theorem flat (w i j n : ℕ) :
    payload w (eqBits i j n)=payload w tru ++ (List.range n).flatMap (emit w i j) := by
  induction n with
  | zero => simp [eqBits]
  | succ n ih =>
    rw [eqBits]
    simp only [payload,BoolFormula.compileRaw,List.flatMap_append,List.flatMap_singleton,
      BoolFormula.rawOutputWire,eq_cost,one_cost,List.range_succ,emit] at *
    rw [ih,List.append_assoc]

theorem eq_print (a : UnaryFn I) (b : UnaryFn J) (t : UnaryFn T) :
    Written (fun x => eqBits (I x) (J x) (T x)) := by
  refine ⟨((UnaryFn.const 1).add ((UnaryFn.const 10).mul t)).of_eq
    (fun x => (eq_cost _ _ _).symm),fun {w} u => ?_⟩
  have x := Shore.Pick.word (a.lift.add UnaryFn.index)
  have y := Shore.Pick.word (b.lift.add UnaryFn.index)
  have q := (x.both y).either (x.flip.both y.flip)
  have count := (UnaryFn.const 1).add ((UnaryFn.const 10).mul UnaryFn.index)
  have c := u.lift.add count
  have f : (fun z => emit (w (pairFst z)) (I (pairFst z)) (J (pairFst z))
      (pairSnd z).length)∈FP :=
    Cobham.appendFn_mem_FP (q.emit c) (gate_print .and false false
      (c.sub (UnaryFn.const 1)) ((c.add (UnaryFn.const 9)).sub (UnaryFn.const 1)))
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP (payload 0 tru))
    (flatMap_range_mem_FP f t.mem_FP)) ?_
  intro z
  rw [flat]
  simp only [List.length_replicate,pairFst_pair,pairSnd_pair]
  rfl

end
end KnotRoundTrip.Next.Saturation.Mask
