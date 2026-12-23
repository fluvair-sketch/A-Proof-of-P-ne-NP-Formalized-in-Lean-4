import HiddenTree
import CountRead
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Multilinear controls on the original 8 by 8 panel coordinates

The large-prime query reads all 64 existential bits of an arbitrary
panel. The midpoint query concerns the two hidden families only and
works over any field where 2 is nonzero. Both use exactly the same
Boolean addresses as HiddenPanel.hidden_panel.
-/
namespace BarrierRoundTrip.ReadPanel
open HiddenPanel
open ExtensionBound (Tree vertex indicator indicator_degree indicator_value multilinear_agree)
open ProjectedDensity (Table Witness project)
open Weave.OddCube (Corner Filling Odd origin)
open MvPolynomial Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

section AllCells
open ExtensionBound.CountRead (Bits Wire base)
variable {p : ℕ} [Fact (Nat.Prime p)]

/-- First the three row coordinates, then the three column coordinates.
Witness coordinates are left in their original positions. -/
def head : Header ≃ Fin 6 := finSumFinEquiv
def order (n : ℕ) : Coords n ≃ Wire 6 n := Equiv.sumCongr head (Equiv.refl _)
def code (r s : Corner) : Bits 6 := header r s ∘ head.symm
def row (c : Bits 6) := unpack (c ∘ head ∘ Sum.inl)
def col (c : Bits 6) := unpack (c ∘ head ∘ Sum.inr)

theorem uncode (r s : Corner) : row (code r s) = r ∧ col (code r s) = s := by
  simp only [row,col,code,unpack,Function.comp_apply,Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

def flatten (T : Table n) : ExtensionBound.CountRead.Matrix 6 n :=
  fun c => T (row c) (col c)

theorem same_table (T : Table n) (r s : Corner) (w : Witness n) :
    flatten T (code r s) w = T r s w := by
  rw [flatten,(uncode r s).1,(uncode r s).2]

private theorem flat_extends (T : Table n) (P : MvPolynomial (Coords n) (ZMod p))
    (ok : Extends T P) :
    ExtensionBound.CountRead.Represents (flatten T) (rename (order n) P) := by
  intro c w
  have eq : (vertex (Sum.elim c w) ∘ order n : Coords n → ZMod p) =
      vertex (address (row c) (col c) w) := by
    unfold address header row col
    rw [bits_unpack,bits_unpack]
    funext j
    rcases j with (i|i)|k <;> rfl
  rw [eval_rename,eq,ok.2]
  rfl

def point (n p : ℕ) [Fact (Nat.Prime p)] : Coords n → ZMod p :=
  ExtensionBound.CountRead.probe 6 n p ∘ order n

def recover (n p : ℕ) (v : ZMod p) : LocalNatural.Block :=
  fun r s => decide (0 < ExtensionBound.CountRead.readCounts 6 n p v (code r s))

/-- The query is independent of the Boolean table, the number of witnesses
in each cell, and the eventual Cauchy mask. -/
theorem recover_project (large : base n ^ 64 < p) (T : Table n)
    (P : MvPolynomial (Coords n) (ZMod p)) (low : ∀ j, degreeOf j P ≤ 1)
    (ok : Extends T P) :
    recover n p (eval (point n p) P) = project T := by
  have small (j : Wire 6 n) : degreeOf j (rename (order n) P) ≤ 1 := by
    obtain ⟨i,rfl⟩ := (order n).surjective j
    rw [degreeOf_rename_of_injective (order n).injective]
    exact low i
  funext r s
  apply decide_eq_decide.mpr
  have h := ExtensionBound.CountRead.all_live (a:=6) (n:=n) (p:=p) large
    (flatten T) _ small (flat_extends T P ok) (code r s)
  simp only [eval_rename,same_table] at h
  exact h

theorem recover_total (large : base n ^ 64 < p) (T : Table n)
    (P : MvPolynomial (Coords n) (ZMod p)) (low : ∀ j, degreeOf j P ≤ 1)
    (ok : Extends T P) (f : Filling) :
    LocalNatural.total f (recover n p (eval (point n p) P)) =
      LocalNatural.total f (project T) :=
  congrArg (LocalNatural.total f) (recover_project large T P low ok)

end AllCells

section Hidden
variable {K : Type} [Field K]

private theorem degree_off {σ τ : Type} {g : σ → τ} (P : MvPolynomial σ K)
    (inj : Function.Injective g) (j : τ) (off : ∀ i, g i ≠ j) :
    degreeOf j (rename g P) = 0 := by
  rw [degreeOf_def,degrees_rename_of_injective inj]
  apply Multiset.count_eq_zero_of_notMem
  intro h
  obtain ⟨i,_,e⟩ := Multiset.mem_map.mp h
  exact off i e

def canonical (b : Bool) (a : Witness n) : MvPolynomial (Coords n) K :=
  lift b (indicator a)

theorem canonical_ok (b : Bool) (a : Witness n) :
    Extends (panel b a) (canonical b a : MvPolynomial (Coords n) K) :=
  lift_extends b ⟨fun i => (indicator_degree _ i).trans (by decide),
    fun y => indicator_value a y⟩

theorem canonical_low (b : Bool) (a : Witness n) (j : Coords n) :
    degreeOf j (canonical b a : MvPolynomial (Coords n) K) ≤ 1 := by
  have hl : Function.Injective (Sum.inl : Header → Coords n) := fun _ _ e => Sum.inl.inj e
  have hr : Function.Injective (Sum.inr : Fin n → Coords n) := fun _ _ e => Sum.inr.inj e
  apply (degreeOf_mul_le _ _ _).trans
  cases j with
  | inl i =>
    rw [degreeOf_rename_of_injective hl,degree_off _ hr _ (by simp),Nat.add_zero]
    exact route_degree _ _
  | inr i =>
    rw [degreeOf_rename_of_injective hr,degree_off _ hl _ (by simp),Nat.zero_add]
    exact indicator_degree _ _

/-- Restrict to row 000 and column 000, then set every witness bit to 1/2. -/
def midpoint (n : ℕ) : Coords n → K :=
  Sum.elim (vertex (header origin origin)) (fun _ => 1/2)

private theorem half_eval (two : (2:K) ≠ 0) (a : Witness n) :
    (2:K)^n * eval (fun _ => (1:K) / 2) (indicator a) = 1 := by
  change (2:K)^n * eval (fun _ => (1:K) / 2)
      (∏ j, if a j then X j else 1 + C (-1 : K) * X j) = 1
  have pow : (2:K)^n = ∏ _ : Fin n, (2:K) := by simp
  rw [pow,map_prod,← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  cases a j
  · simp only [Bool.false_eq_true,ite_false,map_add,map_one,map_mul,eval_C,eval_X]
    rw [neg_one_mul,← sub_eq_add_neg,mul_sub,mul_one,mul_div_cancel₀ _ two]
    rw [← one_add_one_eq_two, add_sub_cancel_right]
  · simp only [ite_true,eval_X]
    exact mul_div_cancel₀ 1 two

/-- No special representation of the multilinear polynomial is assumed.
The unique witness a is never passed to the query. -/
theorem at_midpoint (two : (2:K) ≠ 0) (b : Bool) (a : Witness n)
    (P : MvPolynomial (Coords n) K) (low : ∀ j, degreeOf j P ≤ 1)
    (ok : Extends (panel b a) P) :
    (2:K)^n * eval (midpoint n) P = if b then 1 else 0 := by
  have agree (v : Coords n → Bool) :
      eval (vertex v) P = eval (vertex v) (canonical b a) := by
    obtain ⟨r,s,w,rfl⟩ := all_addresses v
    rw [ok.2,(canonical_ok b a).2]
  rw [multilinear_agree P _ low (canonical_low b a) agree,canonical,lift_eval]
  change (2:K)^n * (eval (vertex (header origin origin)) (routePoly b) *
      eval (fun _ => (1:K) / 2) (indicator a)) = _
  rw [route_value,mul_left_comm,half_eval two,mul_one]
  cases b <;> simp [route,origin]

abbrev Single (K : Type) := fun _ : Unit => K

def test (n : ℕ) (K : Type) [Field K] : Tree (Single K) (Coords n) :=
  .ask () (midpoint n) fun v => .leaf (decide ((2:K)^n * v = 1))

def Works (R : Tree (Single K) (Coords n)) : Prop :=
  ∀ (b : Bool) (a : Witness n) (P : MvPolynomial (Coords n) K),
    (∀ j, degreeOf j P ≤ 1) → Extends (panel b a) P → R.run (fun _ => P) = b

theorem correct (two : (2:K) ≠ 0) (n : ℕ) : Works (test n K) := by
  intro b a P low ok
  change decide ((2:K)^n * eval (midpoint n) P = 1) = b
  rw [at_midpoint two b a P low ok]
  cases b <;> simp

variable [Fintype K]

theorem positive_depth (R : Tree (Single K) (Coords n)) (solves : Works R) : 0 < R.depth := by
  cases R with
  | leaf bit =>
    let a : Witness n := fun _ => false
    have both (b : Bool) : bit = b :=
      solves b a (canonical b a) (canonical_low b a) (canonical_ok b a)
    exact (Bool.false_ne_true ((both false).symm.trans (both true))).elim
  | ask => exact Nat.succ_pos _

theorem exact_one (two : (2:K) ≠ 0) (n : ℕ) :
    Works (test n K) ∧ (test n K).depth = 1 ∧
    ∀ R : Tree (Single K) (Coords n), Works R → 1 ≤ R.depth := by
  refine ⟨correct two n,?_,positive_depth⟩
  rw [test,Tree.depth]
  simp [Tree.depth]

/-- The same two Boolean families, finite field and Cauchy mask give
different query costs depending on which extensions must be handled. -/
theorem contrast (two : (2:K) ≠ 0) (n : ℕ) {f : Filling} (hf : Odd f) :
    ((test n K).depth = 1 ∧ ∀ (b : Bool) (a : Witness n) (P : MvPolynomial (Coords n) K),
      (∀ j, degreeOf j P ≤ 1) → Extends (panel b a) P →
      ((test n K).run (fun _ => P) = true ↔ LocalNatural.total f (project (panel b a)) = 1)) ∧
    (∃ R : Tree (Single K) (Coords n), Solves f R ∧ R.depth = 2^n) ∧
    ∀ R : Tree (Single K) (Coords n), Solves f R → 2^n ≤ R.depth := by
  refine ⟨⟨(exact_one two n).2.1,?_⟩,optimal hf n (),lower hf⟩
  intro b a P low ok
  rw [correct two n b a P low ok,outcome hf]

end Hidden
end
end BarrierRoundTrip.ReadPanel

#print axioms BarrierRoundTrip.ReadPanel.same_table
#print axioms BarrierRoundTrip.ReadPanel.recover_project
#print axioms BarrierRoundTrip.ReadPanel.recover_total
#print axioms BarrierRoundTrip.ReadPanel.at_midpoint
#print axioms BarrierRoundTrip.ReadPanel.exact_one
#print axioms BarrierRoundTrip.ReadPanel.contrast
