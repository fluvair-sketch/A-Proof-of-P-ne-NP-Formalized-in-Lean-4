import MobiusEndpoint

/-!
# Orienting two-cycles by a polynomial-time order

A witness for strict lexicographic order is a position in the right word.
The prefixes agree up to that position, where either the left word ends
or its bit is false and the right bit is true.
-/

namespace SingleFlip

open Complexity PNP
open scoped Classical

def Before (x y : List Bool) : Prop :=
  ∃ i < y.length, x.take i = y.take i ∧
    (i = x.length ∨ (x[i]?.getD false ≠ true ∧ y[i]?.getD false = true))

private theorem before_nil (x : List Bool) : ¬ Before x [] := by
  rintro ⟨i, hi, _⟩
  exact Nat.not_lt_zero i hi

private theorem nil_before (b : Bool) (y : List Bool) : Before [] (b :: y) :=
  ⟨0, Nat.zero_lt_succ _, rfl, Or.inl rfl⟩

private theorem before_cons (a b : Bool) (x y : List Bool) :
    Before (a :: x) (b :: y) ↔
      (a ≠ true ∧ b = true) ∨ (a = b ∧ Before x y) := by
  constructor
  · rintro ⟨i, hi, he, hc⟩
    cases i with
    | zero =>
      left
      simpa using hc
    | succ i =>
      rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at he
      exact Or.inr ⟨he.1, i, Nat.lt_of_succ_lt_succ hi, he.2, by simpa using hc⟩
  · rintro (h | ⟨rfl, i, hi, he, hc⟩)
    · refine ⟨0, Nat.zero_lt_succ _, rfl, Or.inr ?_⟩
      simpa using h
    · refine ⟨i + 1, Nat.succ_lt_succ hi, ?_, ?_⟩
      · rw [List.take_succ_cons, List.take_succ_cons, he]
      · simpa using hc

theorem before_irrefl (x : List Bool) : ¬ Before x x := by
  induction x with
  | nil => exact before_nil []
  | cons a x ih => cases a <;> simp [before_cons, ih]

theorem before_swap (x y : List Bool) (hne : x ≠ y) : Before x y ↔ ¬ Before y x := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact (hne rfl).elim
    | cons b y => simp [nil_before, before_nil]
  | cons a x ih =>
    cases y with
    | nil => simp [nil_before, before_nil]
    | cons b y =>
      cases a <;> cases b <;> simp [before_cons] at hne ⊢ <;> exact ih y hne

theorem before_trans (x y z : List Bool) (hxy : Before x y) (hyz : Before y z) :
    Before x z := by
  induction x generalizing y z with
  | nil =>
    cases z with
    | nil => exact (before_nil y hyz).elim
    | cons c z => exact nil_before c z
  | cons a x ih =>
    cases y with
    | nil => exact (before_nil _ hxy).elim
    | cons b y =>
      cases z with
      | nil => exact (before_nil _ hyz).elim
      | cons c z =>
        rw [before_cons] at hxy hyz ⊢
        rcases hxy with h | ⟨rfl, h⟩
        · rcases hyz with h' | ⟨rfl, _⟩
          · exact (h'.1 h.2).elim
          · exact Or.inl h
        · rcases hyz with h' | ⟨rfl, h'⟩
          · exact Or.inl h'
          · exact Or.inr ⟨rfl, ih y z h h'⟩

private theorem equal_pred {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred fun z => a z = b z := by
  have hlen : ∀ z, (Cobham.eqFlag (a z) (b z)).length ≤ 1 := by
    intro z
    rcases Cobham.eqFlag_flag (a z) (b z) with h | h <;> simp [h]
  exact (FPPred.of_bounded_key (eqFlagFn_mem_FP ha hb) hlen (fun s => s = [true])).of_iff
    fun z => Cobham.eqFlag_eq_true_iff (a z) (b z)

/-- The comparison works on arbitrary polynomial-time outputs. -/
theorem before_FP {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred fun z => Before (a z) (b z) := by
  have ha' := mem_FP_comp pairFst_mem_FP ha
  have hb' := mem_FP_comp pairFst_mem_FP hb
  have same := equal_pred (take_mem_FP ha' UnaryFn.index) (take_mem_FP hb' UnaryFn.index)
  have ends := FPPred.eq UnaryFn.index (UnaryFn.length ha')
  have bitA := FPPred.getBit ha' UnaryFn.index
  have bitB := FPPred.getBit hb' UnaryFn.index
  have test := same.and (ends.or (bitA.not.and bitB))
  refine (FPPred.exists_lt (UnaryFn.length hb) test).of_iff fun z => ?_
  simp only [Before, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate, ne_eq]

/-- A single language compares all pairs in strict lexicographic order. -/
theorem linear : ∃ L ∈ P,
    (∀ x : List Bool, Complexity.pair x x ∉ L) ∧
    (∀ x y : List Bool, x ≠ y → (Complexity.pair x y ∈ L ↔ Complexity.pair y x ∉ L)) ∧
    ∀ x y z : List Bool, Complexity.pair x y ∈ L → Complexity.pair y z ∈ L →
      Complexity.pair x z ∈ L := by
  let L : Language := {w | Before (pairFst w) (pairSnd w)}
  have mem (x y : List Bool) : Complexity.pair x y ∈ L ↔ Before x y := by
    change Before (pairFst (Complexity.pair x y)) (pairSnd (Complexity.pair x y)) ↔ _
    rw [pairFst_pair, pairSnd_pair]
  refine ⟨L, FPPred.mem_P (before_FP pairFst_mem_FP pairSnd_mem_FP), ?_, ?_, ?_⟩
  · exact fun x h => before_irrefl x ((mem x x).mp h)
  · intro x y h
    rw [mem, mem]
    exact before_swap x y h
  · intro x y z h g
    exact (mem x z).mpr (before_trans x y z ((mem x y).mp h) ((mem y z).mp g))

/-- Pick exactly the smaller endpoint of each nontrivial two-cycle. -/
theorem orient (f : List Bool → List Bool) (hf : f ∈ FP) :
    ∃ L ∈ P, ∀ x, f (f x) = x → f x ≠ x → (x ∈ L ↔ f x ∉ L) := by
  refine ⟨{x | Before x (f x)}, FPPred.mem_P (before_FP id_mem_FP hf), ?_⟩
  intro x hx hne
  change Before x (f x) ↔ ¬ Before (f x) (f (f x))
  rw [hx]
  exact before_swap x (f x) hne.symm

/-- One level, depending only on the map, separates every such two-cycle. -/
theorem split (f : List Bool → List Bool) (hf : f ∈ FP) :
    ∃ k, ∀ x, f (f x) = x → f x ≠ x →
      PNP.TriangleSimulation.signature k x ≠ PNP.TriangleSimulation.signature k (f x) := by
  obtain ⟨L, hL, flip⟩ := orient f hf
  obtain ⟨k, cap⟩ := (FixedTests.test_iff L).mp hL
  refine ⟨k, fun x hx hne eq => ?_⟩
  have same : x ∈ L ↔ f x ∈ L := decide_eq_decide.mp (cap.constant_on_types eq)
  have opposite := flip x hx hne
  have hn : f x ∉ L := fun h => opposite.mp (same.mpr h) h
  exact hn (same.mp (opposite.mpr hn))

end SingleFlip
