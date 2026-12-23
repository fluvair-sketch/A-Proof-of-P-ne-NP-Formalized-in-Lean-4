import ExitInvariant

/-! Absolute fields on a native two-slot query. The initial word
comparator and its four lemmas are reproduced from the local
QuantStopPrint.lean, where they are private. -/
namespace KnotRoundTrip.Next.Shore.Verdict
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k j t w n pad : ℕ} {A B M : TM 1}

open Coast.Native
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant (Packet rows yes reader value)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (Loc Old prior heads_available prior_at)
variable {P : Packet} {F : Rule P.D.toTM} {r : Bits}

open BoolFormula (var tru fls conj disj neg)
open Coast.Table (atBit)
variable {D : TMDesc} {m : Meta D.toTM.Q} {a : Addr} {v : Ink}

def word (i : ℕ) : List Bool → BoolFormula
  | [] => tru
  | b :: t => conj (if b then var i else neg (var i)) (word (i+1) t)

theorem word_cost (i : ℕ) (s : List Bool) : (word i s).size ≤ 3*s.length+1 := by
  induction s generalizing i with
  | nil => simp [word, BoolFormula.size]
  | cons b t ih =>
    have h := ih (i+1)
    cases b <;> simp [word, BoolFormula.size] <;> omega

theorem word_shape {i j : ℕ} {s : List Bool} (h : j ∈ (word i s).vars) :
    j < i+s.length := by
  induction s generalizing i with
  | nil => simp [word, BoolFormula.vars] at h
  | cons b t ih =>
    have mem : j = i ∨ j ∈ (word (i+1) t).vars := by
      cases b <;> simpa [word, BoolFormula.vars] using h
    rw [List.length_cons]
    rcases mem with rfl | h'
    · omega
    have := ih h'
    omega

theorem word_eval (pre got want suf : List Bool) (len : got.length = want.length) :
    (word pre.length want).eval (atBit (pre ++ got ++ suf)) = true ↔ got = want := by
  induction want generalizing pre got with
  | nil =>
    have e := List.length_eq_zero_iff.mp len
    simp [word, BoolFormula.eval, e]
  | cons b t ih =>
    cases got with
    | nil => simp at len
    | cons c u =>
      have h : atBit (pre ++ (c :: u) ++ suf) pre.length = c := by
        rw [atBit, List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp
      have r : (word (pre.length+1) t).eval (atBit (pre ++ (c :: u) ++ suf)) = true ↔
          u = t := by
        simpa only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
          List.cons_append, List.nil_append] using ih (pre ++ [c]) u (by simpa using len)
      simp only [List.append_assoc, List.cons_append] at h r
      cases b <;> simp [word, BoolFormula.eval, h, r]

theorem field (pre got suf : List Bool) {x want : List Bool} {j : ℕ}
    (loc : x = pre ++ got ++ suf) (off : j = pre.length) (len : got.length = want.length) :
    (word j want).eval (atBit x) = true ↔ got = want := by
  rw [loc, off]
  exact word_eval pre got want suf len


def states (D : TMDesc) (s : D.toTM.Q → Prop) : List D.toTM.Q :=
  (Finset.univ.filter s).toList
def testStates (D : TMDesc) (w : ℕ) : List D.toTM.Q → BoolFormula
  | [] => fls
  | q::s => disj (word w (Nat.toBits w q.val)) (testStates D w s)

theorem testCost (D : TMDesc) (w : ℕ) (s : List D.toTM.Q) :
    (testStates D w s).size≤1+(3*w+2)*s.length := by
  induction s with
  | nil => simp [testStates,BoolFormula.size]
  | cons q s ih =>
    have e := word_cost w (Nat.toBits w q.val)
    rw [Nat.length_toBits] at e
    rw [testStates,BoolFormula.size,List.length_cons,Nat.mul_succ];omega

theorem shape (D : TMDesc) (w : ℕ) (s : List D.toTM.Q) :
    ∀ j ∈ (testStates D w s).vars, j<Coast.Native.width w := by
  induction s with
  | nil => simp [testStates,BoolFormula.vars]
  | cons q s ih =>
    intro j k
    rw [testStates,BoolFormula.vars,Finset.mem_union] at k
    rcases k with u|u
    · have e := word_shape u
      rw [Nat.length_toBits] at e;unfold Coast.Native.width;omega
    exact ih _ u

theorem state_field (l : D.w<w) (q : D.toTM.Q) (t : ℕ) (m : Meta D.toTM.Q)
    (a : Addr) (v : Ink) :
    (word w (Nat.toBits w q.val)).eval (atBit (query D w t m a v))=true ↔ m.state=q := by
  have bound (s : D.toTM.Q) : s.val < 2^w :=
    lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt) (Nat.pow_lt_pow_right (by decide) l)
  let rest := Nat.toBits w m.inputHead ++ Nat.toBits w m.workHead ++ Nat.toBits w m.outHead ++
    (keepAddressBits w (a 0) ++ keepAddressBits w (a 1)) ++
    (initialValueBits (v 0) ++ initialValueBits (v 1))
  refine (field (Nat.toBits w t) (Nat.toBits w m.state.val) rest ?_ ?_ ?_).trans ?_
  · simp only [format,typedInvHeader,rest,List.append_assoc]
  · rw [Nat.length_toBits]
  · rw [Nat.length_toBits,Nat.length_toBits]
  exact ⟨fun e => Fin.ext (Coast.Native.faithful (bound _) (bound _) e),fun e => by rw [e]⟩

theorem check_states (l : D.w<w) (q : D.toTM.Q → Prop) (t : ℕ) (m : Meta D.toTM.Q)
    (a : Addr) (v : Ink) :
    (testStates D w (states D q)).eval (atBit (query D w t m a v))=true ↔ q m.state := by
  have h (s : List D.toTM.Q) :
      (testStates D w s).eval (atBit (query D w t m a v))=true ↔ m.state∈s := by
    induction s with
    | nil => simp [testStates,BoolFormula.eval]
    | cons y s ih => rw [testStates,BoolFormula.eval,Bool.or_eq_true,state_field l,ih,List.mem_cons]
  rw [h];simp [states]

end
end KnotRoundTrip.Next.Shore.Verdict
