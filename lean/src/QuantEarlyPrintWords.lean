import QuantEarlyData
import CoastTree

/-! Linear-size comparisons against fixed big-endian words. At each
position only one branch continues the comparison, so the suffix formula
occurs once, even when the interval spans many times. -/
namespace CoastlineQ.Quant.Early
open Complexity Complexity.TM KnotRoundTrip.Next.Coast
open BoolFormula (var tru conj disj neg)
open scoped Classical
noncomputable section

namespace Words

/-- With lower=true the fixed word is a lower bound, otherwise an upper bound. -/
def cmp (lower : Bool) (i : ℕ) : List Bool → BoolFormula
  | [] => tru
  | b :: s =>
    let p := if lower then var i else neg (var i)
    let rest := cmp lower (i+1) s
    if lower = b then conj p rest else disj p rest

theorem cost (lower : Bool) (i : ℕ) (s : List Bool) :
    (cmp lower i s).size ≤ 3*s.length+1 := by
  induction s generalizing i with
  | nil => simp [cmp, BoolFormula.size]
  | cons b s ih =>
    have := ih (i+1)
    cases lower <;> cases b <;> simp [cmp, BoolFormula.size] <;> omega

theorem shape {lower : Bool} {i j : ℕ} {s : List Bool} (h : j ∈ (cmp lower i s).vars) :
    j < i + s.length := by
  induction s generalizing i with
  | nil => simp [cmp, BoolFormula.vars] at h
  | cons b s ih =>
    have mem : j = i ∨ j ∈ (cmp lower (i+1) s).vars := by
      cases lower <;> cases b <;> simpa [cmp, BoolFormula.vars] using h
    rw [List.length_cons]
    rcases mem with rfl | h'
    · omega
    have := ih h'
    omega

theorem eval (lower : Bool) (pre got want suf : List Bool) (len : got.length = want.length) :
    (cmp lower pre.length want).eval (Table.atBit (pre ++ got ++ suf)) = true ↔
      (if lower then Nat.fromBits want ≤ Nat.fromBits got
       else Nat.fromBits got ≤ Nat.fromBits want) := by
  induction want generalizing pre got with
  | nil =>
    have e := List.length_eq_zero_iff.mp len
    simp [cmp, BoolFormula.eval, e]
  | cons b t ih =>
    cases got with
    | nil => simp at len
    | cons c u =>
      have h : Table.atBit (pre ++ (c :: u) ++ suf) pre.length = c := by
        rw [Table.atBit, List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp
      have size : u.length = t.length := by simpa using len
      have r := ih (pre ++ [c]) u size
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
        List.cons_append, List.nil_append] at h r
      have lo := Nat.fromBits_lt_pow_length u
      have hi := Nat.fromBits_lt_pow_length t
      rw [size] at lo
      cases lower <;> cases b <;> cases c <;>
        simp [cmp, BoolFormula.eval, h, r, Nat.fromBits, size] <;> omega

def exactWord (i : ℕ) (s : List Bool) := conj (cmp false i s) (cmp true i s)

theorem exact_cost (i : ℕ) (s : List Bool) : (exactWord i s).size ≤ 6*s.length+3 := by
  have a := cost false i s
  have b := cost true i s
  simp only [exactWord, BoolFormula.size]
  omega

theorem exact_shape {i j : ℕ} {s : List Bool} (h : j ∈ (exactWord i s).vars) :
    j < i + s.length := by
  simp only [exactWord, BoolFormula.vars, Finset.mem_union] at h
  exact h.elim shape shape

theorem field (pre got suf : List Bool) {x want : List Bool} {j : ℕ}
    (loc : x = pre ++ got ++ suf) (off : j = pre.length) (len : got.length = want.length) :
    (exactWord j want).eval (Table.atBit x) = true ↔ got = want := by
  rw [loc, off, exactWord, BoolFormula.eval, Bool.and_eq_true,
    eval false pre got want suf len, eval true pre got want suf len]
  exact ⟨fun h => Nat.fromBits_inj_of_length_eq len (Nat.le_antisymm h.1 h.2),
    fun e => by subst got; exact ⟨le_rfl, le_rfl⟩⟩

end Words

abbrev Check (D : TMDesc) := ℕ → Native.Meta D.toTM.Q → Native.Addr → Native.Ink → Prop

def Tests (D : TMDesc) (w n : ℕ) (P : Check D) : Prop :=
  ∃ G : BoolFormula, (∀ i ∈ G.vars, i < Native.width w) ∧ G.size ≤ n ∧
    ∀ t m (a : Native.Addr) (v : Native.Ink), Native.NativeFits w t m a →
      (G.eval (Table.atBit (Native.query D w t m a v)) = true ↔ P t m a v)

namespace Tests
variable {D : TMDesc} {w n k : ℕ} {P Q : Check D}

theorem adjust (h : Tests D w n P) (budget : n ≤ k)
    (e : ∀ t m a v, P t m a v ↔ Q t m a v) : Tests D w k Q := by
  obtain ⟨G, shape, cost, eval⟩ := h
  exact ⟨G, shape, cost.trans budget, fun t m a v fit => (eval t m a v fit).trans (e t m a v)⟩

theorem both (h : Tests D w n P) (g : Tests D w k Q) :
    Tests D w (n+k+1) (fun t m a v => P t m a v ∧ Q t m a v) := by
  obtain ⟨G, vars, cost, eval⟩ := h
  obtain ⟨F, vars', cost', eval'⟩ := g
  refine ⟨conj G F, ?_, by simp only [BoolFormula.size]; omega, ?_⟩
  · intro i hi
    exact (Finset.mem_union.mp hi).elim (vars i) (vars' i)
  intro t m a v fit
  rw [BoolFormula.eval, Bool.and_eq_true, eval t m a v fit, eval' t m a v fit]

theorem implies (h : Tests D w n P) (g : Tests D w k Q) :
    Tests D w (n+k+2) (fun t m a v => P t m a v → Q t m a v) := by
  obtain ⟨G, vars, cost, eval⟩ := h
  obtain ⟨F, vars', cost', eval'⟩ := g
  refine ⟨disj (neg G) F, ?_, by simp only [BoolFormula.size]; omega, ?_⟩
  · intro i hi
    exact (Finset.mem_union.mp hi).elim (vars i) (vars' i)
  intro t m a v fit
  dsimp only
  rw [← eval t m a v fit, ← eval' t m a v fit]
  cases hG : G.eval (Table.atBit (Native.query D w t m a v)) <;>
    simp [BoolFormula.eval, hG]

theorem collect {α : Type} (L : List α) (R : α → Check D)
    (h : ∀ j ∈ L, Tests D w n (R j)) :
    Tests D w ((n+1)*L.length+1) (fun t m a v => ∀ j ∈ L, R j t m a v) := by
  induction L with
  | nil =>
    exact ⟨tru, by simp [BoolFormula.vars], by simp [BoolFormula.size],
      fun _ _ _ _ _ => by simp [BoolFormula.eval]⟩
  | cons j l ih =>
    have first := h j (List.mem_cons_self ..)
    have rest := ih (fun i hi => h i (List.mem_cons_of_mem j hi))
    apply (first.both rest).adjust
    · rw [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
    intro t m a v
    simp

end Tests
end
end CoastlineQ.Quant.Early
