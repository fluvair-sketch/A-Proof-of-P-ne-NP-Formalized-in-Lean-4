import PickUniform
import CubeOneRead

/-! The set of protected control states is fixed before the input length.
Test it with a fixed suffix of the state field. Only the offset into the
serialized original query grows. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.TM Complexity.CircuitCode BoolFormula
open CoastlineQ CoastlineQ.Quant Coast.Native
open Shore.Pick (Written)
open scoped Classical
noncomputable section
variable {D : TMDesc} {w t n : ℕ} {Z : W → ℕ}

private theorem crop (n w a : ℕ) : (Nat.toBits (n+w) a).drop n=Nat.toBits w a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,Nat.toBits,List.drop_succ_cons,ih]

theorem print_cmp (lower : Bool) (s : W) (off : UnaryFn Z) :
    Written (fun x => Early.Words.cmp lower (Z x) s) := by
  induction s generalizing Z with
  | nil => exact Shore.Pick.constant (p:=fun _ => true) (FPPred.const _)
  | cons a l ih =>
    have rest := ih (off.add (UnaryFn.const 1))
    have bit := Shore.Pick.word off
    cases lower <;> cases a
    · exact bit.flip.both rest
    · exact bit.flip.either rest
    · exact bit.either rest
    exact bit.both rest

def start (D : TMDesc) (w : ℕ) := w+(w-(D.w+1))
def entry (D : TMDesc) (w : ℕ) (s : D.toTM.Q) :=
  Early.Words.exactWord (start D w) (Nat.toBits (D.w+1) s.val)
def selector (D : TMDesc) (w : ℕ) : List D.toTM.Q → BoolFormula
  | [] => fls
  | s::v => disj (entry D w s) (selector D w v)
def fixed (D : TMDesc) (Q : D.toTM.Q → Prop) := (Finset.univ.filter Q).toList
def control (D : TMDesc) (w : ℕ) (Q : D.toTM.Q → Prop) := selector D w (fixed D Q)

theorem print_state (D : TMDesc) (S : List D.toTM.Q) (bound : UnaryFn Z) :
    Written (fun x => selector D (Z x) S) := by
  induction S with
  | nil => exact Shore.Pick.constant (p:=fun _ => false) (FPPred.const _)
  | cons a v ih =>
    have off := bound.add (bound.sub (UnaryFn.const (D.w+1)))
    have form : Written (fun x => entry D (Z x) a) :=
      (print_cmp false _ off).both (print_cmp true _ off)
    exact form.either ih

def ctrlCost (D : TMDesc) (S : List D.toTM.Q) := 1+(6*(D.w+1)+4)*S.length
theorem fee (D : TMDesc) (w : ℕ) (S : List D.toTM.Q) :
    (selector D w S).size≤ctrlCost D S := by
  induction S with
  | nil => simp [selector,ctrlCost,BoolFormula.size]
  | cons a l ih =>
    have cost := Early.Words.exact_cost (start D w) (Nat.toBits (D.w+1) a.val)
    rw [Nat.length_toBits] at cost
    unfold ctrlCost at *
    rw [selector,entry,BoolFormula.size,List.length_cons,Nat.mul_succ]
    omega

theorem legal (home : D.w<w) (S : List D.toTM.Q) :
    Groups.legal (width w) (selector D w S) := by
  induction S with
  | nil => simp [selector,Groups.legal,BoolFormula.vars]
  | cons a s ih =>
    intro i mem
    rw [selector,BoolFormula.vars,Finset.mem_union] at mem
    rcases mem with h|h
    · have b := Early.Words.exact_shape (show i∈(Early.Words.exactWord
        (start D w) (Nat.toBits (D.w+1) a.val)).vars from h)
      rw [Nat.length_toBits,start] at b
      unfold width;omega
    exact ih _ h

theorem evaluate (home : D.w<w) (s : D.toTM.Q) (m : Meta D.toTM.Q) (a : Addr) (v : Ink) :
    (entry D w s).eval (Coast.Table.atBit (query D w t m a v))=true ↔ m.state=s := by
  let b := D.w+1
  let l := w-b
  let first := Nat.toBits w t ++ (Nat.toBits w m.state.val).take l
  let after := Nat.toBits w m.inputHead ++ Nat.toBits w m.workHead ++ Nat.toBits w m.outHead ++
        (keepAddressBits w (a 0) ++ keepAddressBits w (a 1)) ++
        (initialValueBits (v 0) ++ initialValueBits (v 1))
  have len : l+b=w := Nat.sub_add_cancel home
  have parts : (Nat.toBits w m.state.val).take l ++ Nat.toBits b m.state.val=Nat.toBits w m.state.val := by
    have eq := crop l b m.state.val
    rw [len] at eq
    rw [←eq,List.take_append_drop]
  have src : query D w t m a v=first++Nat.toBits b m.state.val++after := by
    unfold first
    rw [List.append_assoc _ _ (Nat.toBits b _),parts]
    simp only [format,typedInvHeader,after,List.append_assoc]
  have loc : start D w=first.length := by
    rw [start,List.length_append,Nat.length_toBits,List.length_take,Nat.length_toBits,
      Nat.min_eq_left (show l≤w by omega)]
  have u := Early.Words.field first (Nat.toBits b m.state.val) after (want:=Nat.toBits b s.val)
    src loc (by rw [Nat.length_toBits,Nat.length_toBits])
  have small (q : D.toTM.Q) : q.val<2^b :=
    (Nat.le_of_lt_succ q.isLt).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self D.w))
  exact u.trans ⟨fun e => Fin.ext (faithful (small _) (small _) e),fun h => by rw [h]⟩

theorem actual (home : D.w<w) (q : D.toTM.Q → Prop)
    (m : Meta D.toTM.Q) (a : Addr) (v : Ink) :
    (control D w q).eval (Coast.Table.atBit (query D w t m a v))=true ↔ q m.state := by
  have work (s : List D.toTM.Q) :
      (selector D w s).eval (Coast.Table.atBit (query D w t m a v))=true ↔ m.state∈s := by
    induction s with
    | nil => simp [selector,BoolFormula.eval]
    | cons k u ih =>
      simp only [selector,BoolFormula.eval,Bool.or_eq_true,evaluate home,ih,List.mem_cons]
  simpa only [control,fixed,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
    using work (fixed D q)

end
end KnotRoundTrip.Next.Saturation.Mask
