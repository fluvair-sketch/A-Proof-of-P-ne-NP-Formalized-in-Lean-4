import CoastEncode
import CoastTree

/-! Replace the upstream answer at halt by the native two-slot safety
test. The checker reads the state, tagged addresses and symbol words
from their original positions. Time and head coordinates are ignored. -/
namespace CoastlineQ.Quant.StopPrint
open Complexity Complexity.TM KnotRoundTrip.Next.Coast
open BoolFormula (var tru conj disj neg)
open scoped Classical
noncomputable section

private def word (i : ℕ) : List Bool → BoolFormula
  | [] => tru
  | b :: t => conj (if b then var i else neg (var i)) (word (i+1) t)

private theorem word_cost (i : ℕ) (s : List Bool) : (word i s).size ≤ 3*s.length+1 := by
  induction s generalizing i with
  | nil => simp [word, BoolFormula.size]
  | cons b t ih =>
    have h := ih (i+1)
    cases b <;> simp [word, BoolFormula.size] <;> omega

private theorem word_shape {i j : ℕ} {s : List Bool} (h : j ∈ (word i s).vars) :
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

private theorem word_eval (pre got want suf : List Bool) (len : got.length = want.length) :
    (word pre.length want).eval (Table.atBit (pre ++ got ++ suf)) = true ↔ got = want := by
  induction want generalizing pre got with
  | nil =>
    have e := List.length_eq_zero_iff.mp len
    simp [word, BoolFormula.eval, e]
  | cons b t ih =>
    cases got with
    | nil => simp at len
    | cons c u =>
      have h : Table.atBit (pre ++ (c :: u) ++ suf) pre.length = c := by
        rw [Table.atBit, List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp
      have r : (word (pre.length+1) t).eval (Table.atBit (pre ++ (c :: u) ++ suf)) = true ↔
          u = t := by
        simpa only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
          List.cons_append, List.nil_append] using ih (pre ++ [c]) u (by simpa using len)
      simp only [List.append_assoc, List.cons_append] at h r
      cases b <;> simp [word, BoolFormula.eval, h, r]

private theorem field (pre got suf : List Bool) {x want : List Bool} {j : ℕ}
    (loc : x = pre ++ got ++ suf) (off : j = pre.length) (len : got.length = want.length) :
    (word j want).eval (Table.atBit x) = true ↔ got = want := by
  rw [loc, off]
  exact word_eval pre got want suf len

private def stopped (D : TMDesc) (w : ℕ) :=
  word w (Nat.toBits w D.toTM.qhalt.val)

private def danger (w : ℕ) :=
  disj
    (conj (word (5*w) (Native.keepAddressBits w (.out 1)))
      (word (7*w+2) (Native.initialValueBits Γ.one)))
    (conj (word (6*w+1) (Native.keepAddressBits w (.out 1)))
      (word (7*w+4) (Native.initialValueBits Γ.one)))

def finish (D : TMDesc) (w : ℕ) (G : BoolFormula) : BoolFormula :=
  disj (conj (stopped D w) (neg (danger w))) (conj (neg (stopped D w)) G)

theorem shape {D : TMDesc} {w : ℕ} {G : BoolFormula}
    (vars : ∀ j ∈ G.vars, j < Native.width w) :
    ∀ j ∈ (finish D w G).vars, j < Native.width w := by
  intro j hj
  simp only [finish, stopped, danger, BoolFormula.vars, Finset.mem_union] at hj
  rcases hj with (h | ((h | h) | (h | h))) | (h | h)
  all_goals
    first
    | exact vars j h
    | have bound := word_shape h
      simp only [Nat.length_toBits, Native.address_size, Native.val_size] at bound
      unfold Native.width
      omega

theorem cost (D : TMDesc) (w : ℕ) (G : BoolFormula) :
    (finish D w G).size ≤ G.size + 32*(w+1) := by
  have s := word_cost w (Nat.toBits w D.toTM.qhalt.val)
  have a := word_cost (5*w) (Native.keepAddressBits w (.out 1))
  have b := word_cost (6*w+1) (Native.keepAddressBits w (.out 1))
  have u := word_cost (7*w+2) (Native.initialValueBits Γ.one)
  have v := word_cost (7*w+4) (Native.initialValueBits Γ.one)
  simp only [Nat.length_toBits, Native.address_size, Native.val_size] at s a b u v
  simp only [finish, stopped, danger, BoolFormula.size]
  omega

private theorem at_halt (D : TMDesc) {w : ℕ} (fit : D.w < w)
    (t : ℕ) (m : Native.Meta D.toTM.Q) (a : Native.Addr) (v : Native.Ink) :
    (stopped D w).eval (Table.atBit (Native.query D w t m a v)) = true ↔
      m.state = D.toTM.qhalt := by
  have bound (s : D.toTM.Q) : s.val < 2^w :=
    lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt) (Nat.pow_lt_pow_right (by decide) fit)
  let tail := Nat.toBits w m.inputHead ++ Nat.toBits w m.workHead ++ Nat.toBits w m.outHead ++
    (Native.keepAddressBits w (a 0) ++ Native.keepAddressBits w (a 1)) ++
    (Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1))
  unfold stopped
  refine (field (Nat.toBits w t) (Nat.toBits w m.state.val) tail ?_ ?_ ?_).trans ?_
  · simp only [Native.format, Native.typedInvHeader, tail, List.append_assoc]
  · rw [Nat.length_toBits]
  · rw [Nat.length_toBits, Nat.length_toBits]
  exact ⟨fun e => Fin.ext (Native.faithful (bound _) (bound _) e), fun e => by rw [e]⟩

private theorem danger_eval (D : TMDesc) {w : ℕ} (pos : 0 < w)
    (t : ℕ) (m : Native.Meta D.toTM.Q) (a : Native.Addr) (v : Native.Ink)
    (bounded : ∀ i, Native.addressAtMost (2^w-1) (a i)) :
    (danger w).eval (Table.atBit (Native.query D w t m a v)) = Native.dangerB a v := by
  let h := Native.typedInvHeader D w t m
  let l := Native.keepAddressBits w (a 0)
  let r := Native.keepAddressBits w (a 1)
  let u := Native.initialValueBits (v 0)
  let z := Native.initialValueBits (v 1)
  let x := Native.query D w t m a v
  let target := Native.keepAddressBits w (.out 1)
  let one := Native.initialValueBits Γ.one
  have layout : x = h ++ (l ++ r) ++ (u ++ z) := Native.format m a v
  have start : h.length = 5*w := Native.head_size m
  have left : l.length = w+1 := Native.address_size _
  have right : r.length = w+1 := Native.address_size _
  have first : u.length = 2 := Native.val_size _
  have second : z.length = 2 := Native.val_size _
  have tlen : target.length = w+1 := Native.address_size _
  have olen : one.length = 2 := Native.val_size _
  have la : (word (5*w) target).eval (Table.atBit x) = true ↔ l = target :=
    field h l (r ++ u ++ z) (by simp only [layout, List.append_assoc])
      start.symm (left.trans tlen.symm)
  have ra : (word (6*w+1) target).eval (Table.atBit x) = true ↔ r = target :=
    field (h ++ l) r (u ++ z) (by simp only [layout, List.append_assoc])
      (by rw [List.length_append]; omega) (right.trans tlen.symm)
  have lv : (word (7*w+2) one).eval (Table.atBit x) = true ↔ u = one :=
    field (h ++ l ++ r) u z (by simp only [layout, List.append_assoc])
      (by simp only [List.length_append]; omega) (first.trans olen.symm)
  have rv : (word (7*w+4) one).eval (Table.atBit x) = true ↔ z = one :=
    field (h ++ l ++ r ++ u) z [] (by simp only [layout, List.append_nil, List.append_assoc])
      (by simp only [List.length_append]; omega) (second.trans olen.symm)
  have cell : Native.addressAtMost (2^w-1) (.out 1) := by
    have two : 2^1 ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by decide) pos
    change 1 ≤ 2^w-1
    omega
  have address (i : Fin 2) : Native.keepAddressBits w (a i) = target ↔ a i = .out 1 :=
    ⟨Native.addresses (bounded i) cell, fun e => by rw [e]⟩
  have symbol (i : Fin 2) : Native.initialValueBits (v i) = one ↔ v i = Γ.one :=
    ⟨fun e => Native.symbols e, fun e => by rw [e]⟩
  have test : (danger w).eval (Table.atBit x) = true ↔
      (a 0 = .out 1 ∧ v 0 = Γ.one) ∨ (a 1 = .out 1 ∧ v 1 = Γ.one) := by
    simp only [l, r, u, z, target, one] at la ra lv rv address symbol
    simp only [danger, BoolFormula.eval, Bool.or_eq_true, Bool.and_eq_true, la, ra, lv, rv,
      address, symbol]
  apply Bool.eq_iff_iff.mpr
  rw [Native.dangerB_correct]
  refine test.trans ⟨?_, ?_⟩
  · rintro (e | e)
    · exact ⟨0, e⟩
    exact ⟨1, e⟩
  rintro ⟨i, e⟩
  fin_cases i
  · exact Or.inl e
  exact Or.inr e

theorem eval (D : TMDesc) {w : ℕ} (fit : D.w < w) (G : BoolFormula)
    (t : ℕ) (m : Native.Meta D.toTM.Q) (a : Native.Addr) (v : Native.Ink)
    (bounded : ∀ i, Native.addressAtMost (2^w-1) (a i)) :
    let x := Native.query D w t m a v
    (finish D w G).eval (Table.atBit x) =
      (if m.state = D.toTM.qhalt then !(Native.dangerB a v) else G.eval (Table.atBit x)) := by
  have halt := at_halt D fit t m a v
  have hit := danger_eval D (Nat.zero_lt_of_lt fit) t m a v bounded
  by_cases e : m.state = D.toTM.qhalt
  · simp [finish, BoolFormula.eval, hit, (halt.mpr e), e]
  simp [finish, BoolFormula.eval, mt halt.mp e, e]

end
end CoastlineQ.Quant.StopPrint
#print axioms CoastlineQ.Quant.StopPrint.shape
#print axioms CoastlineQ.Quant.StopPrint.cost
#print axioms CoastlineQ.Quant.StopPrint.eval
