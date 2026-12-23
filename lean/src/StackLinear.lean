import StackPairs
import StackRead

/-! A full outer existential layer cannot in general be collapsed
to one canonical multilinear query over a bounded alphabet. Partition
the diagonal inputs by the common scalar on the outer coordinates.
The off-diagonal cross tests are essential for this count. -/
namespace BarrierRoundTrip.StackLinear
open StackPairs ExtensionBound MvPolynomial Finset
open Weave.OddCube (Filling)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

variable {m n : ℕ} {ι : Type*} {K : ι → Type} [∀ i, Field (K i)]
  [∀ i, Fintype (K i)]

def world (K : ι → Type) [∀ i, Field (K i)] (n : ℕ) (x y : Vec m) :
    OnlineExtension.Family K (Stack.Axes m n) := fun _ => extension n x y

def agrees (R : Tree K (Stack.Axes m n)) (S : Finset (Vec m)) :=
  ∀ x ∈ S, ∀ y ∈ S, R.run (world K n x y) = true ↔ differs x y

def solves (f : Filling) (R : Tree K (Stack.Axes m n)) :=
  ∀ T : Stack.Tables m n, ∀ P : OnlineExtension.Family K (Stack.Axes m n),
    (∀ i, (∀ j, degreeOf j (P i) ≤ 1) ∧ StackRead.Represents T (P i)) →
      (R.run P = true ↔ Stack.accepts f T)

omit [∀ i, Fintype (K i)] in
theorem all_pairs {f : Filling} (hf : Weave.OddCube.Odd f) {R : Tree K (Stack.Axes m n)}
    (ok : solves f R) : agrees R univ := by
  intro x _ y _
  have valid (i) : (∀ j, degreeOf j (world K n x y i) ≤ 1) ∧
      StackRead.Represents (pair n x y) (world K n x y i) :=
    ⟨low _ _ _,represents x y⟩
  exact (ok _ _ valid).trans (criterion hf n x y)

/-- Within one scalar class, not just the equal pairs but every cross
pair must execute the same next subtree. Only the cost on (x,x) is capped. -/
theorem pack (Q : ℕ) (large : 0 < Q) (sizes : ∀ i, Fintype.card (K i) ≤ Q)
    (R : Tree K (Stack.Axes m n)) (S : Finset (Vec m)) (d : ℕ)
    (ok : agrees R S) (cap : ∀ x ∈ S, Stack.spent R (world K n x x) ≤ d) :
    S.card ≤ Q^d := by
  induction R generalizing S d with
  | leaf b =>
    apply le_trans _ (show 1 ≤ Q^d from Nat.pow_pos large)
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have no : b ≠ true := fun e => identical x ((ok x hx x hx).mp e)
    by_contra ne
    rcases distinguish x y ne with l|r
    · exact no ((ok x hx y hy).mpr l)
    · exact no ((ok y hy x hx).mpr r)
  | ask i z next ih =>
    cases d with
    | zero =>
      have empty : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have bad := cap x hx
        rw [Stack.spent] at bad
        omega
      simp [empty]
    | succ d =>
      let c := fun x : Vec m => scalar z x
      let key := fun u => answer z u u
      have branch (b : K i) : (S.filter (fun x => c x=b)).card ≤ Q^d := by
        apply ih (key b)
        · intro x hx y hy
          obtain ⟨xs,xe⟩ := mem_filter.mp hx
          obtain ⟨ys,ye⟩ := mem_filter.mp hy
          have a := ok x xs y ys
          have val : eval z (world K n x y i) = key b :=
            (evaluation z x y).trans (congrArg₂ (answer z) xe ye)
          rw [Tree.run,val] at a
          exact a
        · intro x hx
          obtain ⟨xs,xe⟩ := mem_filter.mp hx
          have a := cap x xs
          have val : eval z (world K n x x i) = key b :=
            (evaluation z x x).trans (congrArg₂ (answer z) xe xe)
          rw [Stack.spent,val] at a
          exact Nat.le_of_succ_le_succ a
      calc
        S.card = ∑ b : K i, (S.filter (fun x => c x=b)).card :=
          Finset.card_eq_sum_card_fiberwise (f:=c) (fun _ _ => mem_univ _)
        _ ≤ ∑ _b : K i, Q^d := Finset.sum_le_sum (fun b _ => branch b)
        _ = Fintype.card (K i) * Q^d := by simp
        _ ≤ Q * Q^d := Nat.mul_le_mul_right _ (sizes i)
        _ = Q^(d+1) := by rw [pow_succ']

/-- A real legal multilinear instance attains the information bound.
This even holds on rejection instances X = Y. -/
theorem actual (s : ℕ) (size : ∀ i, Fintype.card (K i) ≤ 2^s) {f : Filling}
    (hf : Weave.OddCube.Odd f) (R : Tree K (Stack.Axes m n)) (ok : solves f R) :
    ∃ x : Vec m, ¬Stack.accepts f (pair n x x) ∧
      2^m ≤ s * Stack.spent R (world K n x x) := by
  let cost := fun x : Vec m => Stack.spent R (world K n x x)
  obtain ⟨x,_,maximal⟩ := Finset.exists_max_image univ cost
    ⟨(fun _ => false),mem_univ _⟩
  have bound := pack (2^s) (Nat.pow_pos (by decide)) size R univ _ (all_pairs hf ok) maximal
  have count : (univ : Finset (Vec m)).card = 2^(2^m) := by
    simp [Vec,ProjectedDensity.Witness]
  rw [count,← pow_mul] at bound
  refine ⟨x,mt (criterion hf n x x).mp (identical x),?_⟩
  exact le_of_not_gt fun lt => (Nat.not_lt_of_ge bound) (Nat.pow_lt_pow_right (by decide) lt)

theorem depth_bound (s : ℕ) (size : ∀ i, Fintype.card (K i) ≤ 2^s) {f : Filling}
    (hf : Weave.OddCube.Odd f) (R : Tree K (Stack.Axes m n)) (ok : solves f R) :
    2^m ≤ s * R.depth := by
  obtain ⟨x,_,big⟩ := actual s size hf R ok
  have le (T : Tree K (Stack.Axes m n)) : Stack.spent T (world K n x x) ≤ T.depth := by
    induction T with
    | leaf => exact le_rfl
    | ask i z next ih =>
      rw [Stack.spent,Tree.depth]
      exact Nat.succ_le_succ ((ih _).trans (Finset.le_sup
        (f:=fun b => (next b).depth) (mem_univ _)))
  exact big.trans (Nat.mul_le_mul_left s (le R))

theorem single_field {F : Type} [Field F] [Fintype F] {s : ℕ}
    (size : Fintype.card F ≤ 2^s) {f : Filling} (hf : Weave.OddCube.Odd f)
    (R : Tree (ReadPanel.Single F) (Stack.Axes m n)) (ok : StackRead.Solves f R) :
    2^m ≤ s * R.depth := by
  apply depth_bound s (fun _ => size) hf R
  intro T P good
  have eq : P = fun _ => P () := by funext j;cases j;rfl
  rw [eq]
  exact ok T _ (good ()).1 (good ()).2

end
end BarrierRoundTrip.StackLinear

#print axioms BarrierRoundTrip.StackLinear.pack
#print axioms BarrierRoundTrip.StackLinear.actual
#print axioms BarrierRoundTrip.StackLinear.depth_bound
#print axioms BarrierRoundTrip.StackLinear.single_field
