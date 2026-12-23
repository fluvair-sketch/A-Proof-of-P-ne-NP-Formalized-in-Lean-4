import CubeMaskFields

/-! No protection predicate is needed for the punctured certificate.
Every active step asks for the ordered head pair. The following circuit
denies exactly that premise, independently of time and all address tags
chosen as the target of the step. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Shore.Pick (Written)
open BoolFormula (var neg conj disj)
open scoped Classical
noncomputable section
variable {D : TMDesc} {w t n : ℕ} {x : W}

def pins (w : ℕ) :=
  conj (neg (var (5*w))) (conj (var (Wire.offset w)) (lock w))

def minus (D : TMDesc) (w : ℕ) (x : W) :=
  conj (neg (entry D w D.toTM.qhalt)) (neg (disj (pins w) (fire w x)))

def omitted (D : TMDesc) (w : ℕ) (x : W) :=
  (minus D w x).compileRaw (width w)

theorem pins_iff (m : Meta D.toTM.Q) (a : Addr) (v : Ink) (fit : NativeFits w t m a) :
    (pins w).eval (Coast.Table.atBit (query D w t m a v))=true ↔ a=Slice.heads m := by
  simp only [pins,BoolFormula.eval,Bool.and_eq_true,locked _ _ _ fit,address0,address1,
    Bool.not_eq_true']
  constructor
  · rintro ⟨first,second,k,h⟩
    funext i
    fin_cases i
    · change a 0=Writable.work m.workHead
      rw [k]
      cases e : a 0 <;> rw [e] at first <;> first | rfl | contradiction
    change a 1=Writable.out m.outHead
    rw [h]
    cases e : a 1 <;> rw [e] at second <;> first | rfl | contradiction
  rintro rfl
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem minus_eval (small : x.length<w) (wide : D.w<w)
    (m : Meta D.toTM.Q) (a : Addr) (v : Ink) (fit : NativeFits w t m a) :
    (minus D w x).eval (Coast.Table.atBit (query D w t m a v))=true ↔
      m.state≠D.toTM.qhalt ∧ ¬(a=Slice.heads m ∨ enabled w x a) := by
  rw [minus,BoolFormula.eval,Bool.and_eq_true,BoolFormula.eval,BoolFormula.eval,
    Bool.not_eq_true',Bool.not_eq_true',← Bool.not_eq_true,← Bool.not_eq_true,
    evaluate wide,BoolFormula.eval,Bool.or_eq_true,pins_iff _ _ _ fit]
  apply and_congr Iff.rfl
  apply not_congr
  simp only [fire,BoolFormula.eval,address0,address1,Bool.and_eq_true,
    Bool.not_eq_true',eval_form _ _ _ small,enabled]

theorem minus_vars (small : x.length<w) (wide : D.w<w) :
    Groups.legal (width w) (minus D w x) := by
  intro i h
  simp only [minus,pins,lock,fire,BoolFormula.vars,Finset.mem_union,Finset.mem_singleton] at h
  rcases h with a|((rfl|rfl|a|a)|(rfl|rfl|a))
  · have u := Early.Words.exact_shape (show i∈
        (Early.Words.exactWord (start D w) (Nat.toBits (D.w+1) D.toTM.qhalt.val)).vars from a)
    rw [Nat.length_toBits,start] at u;unfold width;omega
  · unfold width;omega
  · unfold width Wire.offset;omega
  · have := eq_shape a;unfold width;omega
  · have := eq_shape a;unfold width Wire.offset at *;omega
  · unfold width;omega
  · unfold width Wire.offset;omega
  exact valid small _ a

theorem minus_bill (time : w=2*n+3) (large : 11*100^2+1≤n)
    (small : x.length≤n) (wide : D.w<w) :
    (omitted D w x).WellFormed (width w) ∧ (omitted D w x).encode.length≤n^3 := by
  obtain ⟨wf,length,_⟩ := Raw.render _ _ (by unfold width;omega)
    (minus_vars (show x.length<w by omega) wide)
  refine ⟨wf,Wide.invoice (by omega) (show 0<100 by decide) (by omega) ?_
    (by unfold width;omega) wf⟩
  have u := Early.Words.exact_cost (start D w) (Nat.toBits (D.w+1) D.toTM.qhalt.val)
  rw [Nat.length_toBits] at u
  rw [omitted,length]
  simp only [minus,entry,pins,lock,fire,form,BoolFormula.size,eq_cost,Shore.Pick.length]
  omega

theorem minus_print (D : TMDesc) {Z : W → ℕ} (u : UnaryFn Z) :
    (fun x => (omitted D (Z x) x).encode)∈FP := by
  have w := (UnaryFn.const 5).mul u
  have y := w.add (u.add (UnaryFn.const 1))
  have m := eq_print ((UnaryFn.const 3).mul u) (w.add (UnaryFn.const 1)) u
  have o := eq_print ((UnaryFn.const 4).mul u) (y.add (UnaryFn.const 1)) u
  have fl := (Shore.Pick.word w).flip.both ((Shore.Pick.word y).both (print_formula u))
  have hp := (Shore.Pick.word w).flip.both ((Shore.Pick.word y).both (m.both o))
  have p := u.add (u.sub (UnaryFn.const (D.w+1)))
  have state : Written (fun z => entry D (Z z) D.toTM.qhalt) :=
    (print_cmp false _ p).both (print_cmp true _ p)
  have program : Written (fun z => minus D (Z z) z) := state.flip.both (hp.either fl).flip
  have len := ((UnaryFn.const 7).mul u).add (UnaryFn.const 6)
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP (Shore.Pick.nat_print program.cost)
    (program.emit len)) fun x => by
      simp only [omitted,RawCircuit.encode,BoolFormula.length_compileRaw,Shore.Pick.payload,width]

end
end KnotRoundTrip.Next.Saturation.Mask
