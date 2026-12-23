import CoastPrint
import Mathlib.Data.Fintype.BigOperators

/-! Compile a Boolean answer on finite labels. Each test may depend on the
pair it separates, but its value must be constant on every width-w fibre.
This lets us count labels, without enumerating the inputs in a fibre. -/
namespace CoastlineQ.Quant.Print
open Complexity Complexity.CircuitCode KnotRoundTrip.Next.Coast
open BoolFormula (var tru fls conj disj neg)
open scoped Classical

abbrev Bits := List Bool

def Affordable {α : Type} (w B : ℕ) (φ : Bits → α) : Prop :=
  ∀ x y : Bits, x.length = w → y.length = w → φ x ≠ φ y →
    ∃ g : BoolFormula, g.size ≤ B ∧ (∀ j ∈ g.vars, j < w) ∧
      g.eval (Table.atBit x) ≠ g.eval (Table.atBit y) ∧
      ∀ u v : Bits, u.length = w → v.length = w → φ u = φ v →
        g.eval (Table.atBit u) = g.eval (Table.atBit v)

def charge (w B K : ℕ) := Table.price w ((2*B+5)*K - (2*B+4))

theorem charge_one (w K : ℕ) : charge w 1 K = Table.charge w K := rfl

private def branch (g p q : BoolFormula) :=
  disj (conj g p) (conj (neg g) q)

variable {α : Type} {w B K m : ℕ} {φ : Bits → α}

/-- A split uses the test twice and adds four connectives. We keep the
overhead on the left to charge at most one fewer split than leaves. -/
theorem tree (cheap : Affordable w B φ) (answer : α → Bool) {A : Finset α}
    (live : ∃ x : Bits, x.length = w ∧ φ x ∈ A) (bound : A.card ≤ K) :
    ∃ p : BoolFormula, (∀ j ∈ p.vars, j < w) ∧
      (∀ x : Bits, x.length = w → φ x ∈ A → p.eval (Table.atBit x) = answer (φ x)) ∧
      p.size + (2*B+4) ≤ (2*B+5)*A.card := by
  induction K generalizing A with
  | zero =>
    obtain ⟨x, _, hx⟩ := live
    have := Finset.card_pos.mpr (show A.Nonempty from ⟨φ x, hx⟩)
    omega
  | succ K ih =>
    obtain ⟨x, wx, hx⟩ := live
    by_cases same : ∀ y : Bits, y.length = w → φ y ∈ A → answer (φ y) = answer (φ x)
    · have pos := Finset.card_pos.mpr (show A.Nonempty from ⟨φ x, hx⟩)
      have h := Nat.mul_le_mul_left (2*B+5) (show 1 ≤ A.card from pos)
      rw [Nat.mul_one] at h
      cases k : answer (φ x)
      · exact ⟨fls, by simp [BoolFormula.vars],
          fun y wy hy => k.symm.trans (same y wy hy).symm, by simp [BoolFormula.size]; omega⟩
      exact ⟨tru, by simp [BoolFormula.vars],
        fun y wy hy => k.symm.trans (same y wy hy).symm, by simp [BoolFormula.size]; omega⟩
    push Not at same
    obtain ⟨y, wy, hy, different⟩ := same
    obtain ⟨g, cost, vars, sep, stable⟩ :=
      cheap x y wx wy (fun e => different (congrArg answer e.symm))
    -- Unused labels go to the false branch. Stability makes this predicate
    -- agree with the test on every realized label.
    let P := fun a : α => ∃ z : Bits, z.length = w ∧ φ z = a ∧ g.eval (Table.atBit z) = true
    have test (z : Bits) (wz : z.length = w) :
        P (φ z) ↔ g.eval (Table.atBit z) = true := by
      constructor
      · rintro ⟨u, wu, hu, r⟩
        exact (stable u z wu wz hu).symm.trans r
      exact fun r => ⟨z, wz, rfl, r⟩
    let U := A.filter P
    let V := A.filter (fun a => ¬P a)
    have both : (∃ z : Bits, z.length = w ∧ φ z ∈ U) ∧
        (∃ z : Bits, z.length = w ∧ φ z ∈ V) := by
      cases sx : g.eval (Table.atBit x) <;> cases sy : g.eval (Table.atBit y) <;>
        simp [sx, sy] at sep
      · exact ⟨⟨y, wy, Finset.mem_filter.mpr ⟨hy, (test y wy).mpr sy⟩⟩,
          ⟨x, wx, Finset.mem_filter.mpr ⟨hx, by simp [test x wx, sx]⟩⟩⟩
      exact ⟨⟨x, wx, Finset.mem_filter.mpr ⟨hx, (test x wx).mpr sx⟩⟩,
        ⟨y, wy, Finset.mem_filter.mpr ⟨hy, by simp [test y wy, sy]⟩⟩⟩
    have total : U.card + V.card = A.card := Finset.card_filter_add_card_filter_not _
    have nonzero (S : Finset α) (t : ∃ z : Bits, z.length = w ∧ φ z ∈ S) : 0 < S.card := by
      obtain ⟨z, _, hz⟩ := t
      exact Finset.card_pos.mpr ⟨φ z, hz⟩
    have u := nonzero U both.1
    have v := nonzero V both.2
    obtain ⟨p, vp, ep, cp⟩ := ih both.1 (by omega)
    obtain ⟨q, vq, eq, cq⟩ := ih both.2 (by omega)
    refine ⟨branch g p q, ?_, ?_, ?_⟩
    · intro j hj
      simp only [branch, BoolFormula.vars, Finset.mem_union] at hj
      rcases hj with (hg|hp)|(hg|hq)
      · exact vars j hg
      · exact vp j hp
      · exact vars j hg
      exact vq j hq
    · intro z wz hz
      by_cases h : g.eval (Table.atBit z) = true
      · simpa [branch, BoolFormula.eval, h] using
          ep z wz (Finset.mem_filter.mpr ⟨hz, (test z wz).mpr h⟩)
      simpa [branch, BoolFormula.eval, h] using
        eq z wz (Finset.mem_filter.mpr ⟨hz, mt (test z wz).mp h⟩)
    · rw [← total, Nat.mul_add]
      simp only [branch, BoolFormula.size]
      omega

theorem emit {α : Type} [Fintype α] {w B : ℕ} {φ : Bits → α}
    (pos : 0 < w) (cheap : Affordable w B φ) (answer : α → Bool) :
    ∃ C : RawCircuit, C.WellFormed w ∧ C.encode.length ≤ charge w B (Fintype.card α) ∧
      ∀ x : Bits, x.length = w → C.eval? x = some (answer (φ x)) := by
  let z := List.replicate w false
  have wz : z.length = w := List.length_replicate
  obtain ⟨p, vars, eval, size⟩ := tree cheap answer (A := Finset.univ)
    ⟨z, wz, Finset.mem_univ _⟩ (le_refl _)
  have fits (x : Bits) (wx : x.length = w) : Table.fits w {x} (answer ∘ φ) p := by
    refine ⟨vars, ?_⟩
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact eval x wx (Finset.mem_univ _)
  obtain ⟨wf, enc, _⟩ := Table.compiled pos _ (fits z wz)
  refine ⟨p.compileRaw w, wf, enc.trans (Table.mono ?_), fun x wx => ?_⟩
  · rw [Finset.card_univ] at size
    omega
  exact (Table.compiled pos _ (fits x wx)).2.2 x (Finset.mem_singleton_self x) wx

/-- Repetitions among the selected coordinates are allowed. -/
def readBits (i : Fin m → Fin w) (x : Bits) (j : Fin m) := Table.atBit x (i j).val

theorem affordable_of_reads {ψ : Bits → Fin m → Bool} (i : Fin m → Fin w)
    (reads : ∀ x : Bits, x.length = w → ∀ j, ψ x j = Table.atBit x (i j).val) :
    Affordable w 1 ψ := by
  intro x y wx wy h
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  refine ⟨var (i j).val, le_rfl, ?_, ?_, ?_⟩
  · simp [BoolFormula.vars]
  · simpa only [BoolFormula.eval, reads x wx, reads y wy] using hj
  intro u v wu wv e
  simpa only [BoolFormula.eval, reads u wu, reads v wv] using congrFun e j

theorem affordable_readBits (i : Fin m → Fin w) : Affordable w 1 (readBits i) :=
  affordable_of_reads i (fun _ _ _ => rfl)

theorem emit_readBits (pos : 0 < w) (i : Fin m → Fin w) (answer : (Fin m → Bool) → Bool) :
    ∃ C : RawCircuit, C.WellFormed w ∧ C.encode.length ≤ Table.charge w (2^m) ∧
      ∀ x : Bits, x.length = w → C.eval? x = some (answer (readBits i x)) := by
  simpa only [charge_one, Fintype.card_pi_const, Fintype.card_bool] using
    emit pos (affordable_readBits i) answer

end CoastlineQ.Quant.Print
