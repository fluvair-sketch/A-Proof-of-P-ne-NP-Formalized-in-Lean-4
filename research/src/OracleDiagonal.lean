import HiddenTree
import Mathlib.Data.Nat.Pairing

/-!
One length-indexed oracle defeating a countable family of adaptive
finite decision trees. Each input n labels the Boolean slice of length
n+6. An individual tree may query arbitrary slices and may change the
field, the length and the point after every reply. A fixed auxiliary
oracle independent of these slices can be absorbed into the tree family.

The trees are supplied as a countable list with a depth condition. This
module does not implement a Turing-machine compiler or a time hierarchy.
-/
namespace BarrierRoundTrip.OracleDiagonal
open BarrierRoundTrip.HiddenPanel (Coords panel address outcome Extends hidden_panel
  indistinguishable ShortSpec short_panel read_one_cell)
open BarrierRoundTrip.ExtensionBound (vertex)
open Weave.OddCube (Corner Filling origin)
open ProjectedDensity (Witness project)
open MvPolynomial Finset
open scoped Classical
noncomputable section

structure Slice {ι : Type*} (K : ι → Type) [∀ i, Field (K i)] (n : ℕ) where
  label : Bool
  word : Witness n
  poly : ∀ i, MvPolynomial (Coords n) (K i)
  valid : ∀ i, Extends (panel label word) (poly i)

abbrev Oracle {ι : Type*} (K : ι → Type) [∀ i, Field (K i)] := ∀ n, Slice K n

inductive Tree {ι : Type*} (K : ι → Type) where
  | leaf (answer : Bool)
  | ask (n : ℕ) (i : ι) (x : Coords n → K i) (next : K i → Tree K)

variable {ι : Type*} {K : ι → Type}

namespace Tree

section Execution
variable [∀ i, Field (K i)]

def run (R : Tree K) (A : Oracle K) : Bool :=
  match R with
  | .leaf b => b
  | .ask m i x next => run (next (eval x ((A m).poly i))) A

/-- One query at a Boolean vertex reads the underlying Boolean panel. -/
def bit (n : ℕ) (i : ι) (r s : Corner) (w : Witness n) (next : Bool → Tree K) :
    Tree K :=
  .ask n i (vertex (address r s w)) (fun z => if z=1 then next true else next false)

theorem run_bit (n : ℕ) (i : ι) (r s : Corner) (w : Witness n) (next : Bool → Tree K)
    (A : Oracle K) :
    (bit n i r s w next).run A = (next (panel (A n).label (A n).word r s w)).run A := by
  rw [bit,run,((A n).valid i).2]
  cases panel (A n).label (A n).word r s w <;> simp

/-- Answer all off-target queries from A, keeping the target slice free. -/
def focus (R : Tree K) (A : Oracle K) (n : ℕ) : ExtensionBound.Tree K (Coords n) :=
  match R with
  | .leaf b => .leaf b
  | .ask m i x next =>
    if e : m = n then
      .ask i (e ▸ x) (fun z => focus (next z) A n)
    else focus (next (eval x ((A m).poly i))) A n

theorem run_focus (R : Tree K) (A B : Oracle K) (n : ℕ)
    (agree : ∀ m, m ≠ n → B m = A m) :
    R.run B = (R.focus A n).run (B n).poly := by
  induction R with
  | leaf => rfl
  | ask m i x next ih =>
    by_cases e : m = n
    · subst m
      rw [run,focus,dite_eq_left rfl,ExtensionBound.Tree.run]
      exact ih _
    · rw [run,focus,dite_eq_right e,agree m e]
      exact ih _

end Execution

variable [∀ i, Fintype (K i)]

def depth : Tree K → ℕ
  | .leaf _ => 0
  | .ask _ i _ next => univ.sup (fun z : K i => depth (next z)) + 1

/-- Largest slice index used anywhere in the tree, across all replies. -/
def ceiling : Tree K → ℕ
  | .leaf _ => 0
  | .ask m i _ next => max m (univ.sup fun z : K i => ceiling (next z))

variable [∀ i, Field (K i)]

theorem preserved (R : Tree K) (A B : Oracle K)
    (agree : ∀ m ≤ R.ceiling, A m = B m) : R.run A = R.run B := by
  induction R with
  | leaf => rfl
  | ask m i x next ih =>
    rw [ceiling] at agree
    rw [run,run,agree m (le_max_left _ _)]
    apply ih
    intro j le
    exact agree j (le.trans ((Finset.le_sup (f:=fun z => (next z).ceiling)
      (mem_univ _)).trans (le_max_right _ _)))

theorem focus_depth (R : Tree K) (A : Oracle K) (n : ℕ) :
    (R.focus A n).depth ≤ R.depth := by
  induction R with
  | leaf => exact le_rfl
  | ask m i x next ih =>
    rw [focus,depth]
    split
    · rw [ExtensionBound.Tree.depth]
      exact Nat.succ_le_succ (Finset.sup_le fun z _ =>
        (ih z).trans (Finset.le_sup (f:=fun y => (next y).depth) (mem_univ z)))
    · exact (ih _).trans ((Finset.le_sup (f:=fun y => (next y).depth)
        (mem_univ _)).trans (Nat.le_succ _))

/-- Change exactly the target slice if needed. All answers at all other
lengths are the ones used while constructing the focused tree. -/
theorem force_error (R : Tree K) (A : Oracle K) (n : ℕ) (small : R.depth < 2^n) :
    ∃ B : Oracle K, (∀ m, m ≠ n → B m = A m) ∧ R.run B ≠ (B n).label := by
  let T := R.focus A n
  have bound : T.count < 2^n :=
    lt_of_le_of_lt (T.count_le_depth.trans (R.focus_depth A n)) small
  obtain ⟨a,H,ok,same⟩ := indistinguishable T bound
  let s : Slice K n := ⟨!T.allZero,a,H (!T.allZero),ok (!T.allZero)⟩
  let B : Oracle K := Function.update A n s
  have hit : B n = s := Function.update_self _ _ _
  have off : ∀ m, m ≠ n → B m = A m := fun _ ne => Function.update_of_ne ne _ _
  refine ⟨B,off,?_⟩
  rw [R.run_focus A B n off,hit]
  change T.run (H (!T.allZero)) ≠ !T.allZero
  rw [same]
  cases T.allZero <;> decide

end Tree

abbrev Family {ι : Type*} (K : ι → Type) := ℕ → ℕ → Tree K

variable [∀ i, Field (K i)] [∀ i, Fintype (K i)]

def Small (M : Family K) := ∀ i d : ℕ, ∃ n > d, (M i n).depth < 2^n

theorem initial_oracle (K : ι → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)] :
    Nonempty (Oracle K) := by
  have each (n : ℕ) : Nonempty (Slice K n) := by
    obtain ⟨a,H,ok,_⟩ := hidden_panel (K:=K) (n:=n) ∅ (by simp)
    exact ⟨⟨false,a,H false,ok false⟩⟩
  exact ⟨fun n => Classical.choice (each n)⟩

private structure Stage {ι : Type*} (K : ι → Type) [∀ i, Field (K i)] where
  cut : ℕ
  data : Oracle K

private def step (M : Family K) (goal : ℕ × ℕ) (s t : Stage K) :=
  s.cut < t.cut ∧ (∀ m ≤ s.cut, t.data m = s.data m) ∧
  ∃ n > goal.2, n ≤ t.cut ∧ (M goal.1 n).ceiling ≤ t.cut ∧
    (M goal.1 n).run t.data ≠ (t.data n).label

private theorem advance (M : Family K) (small : Small M) (goal : ℕ × ℕ) (s : Stage K) :
    ∃ t, step M goal s t := by
  obtain ⟨n,large,cheap⟩ := small goal.1 (max goal.2 s.cut)
  have fresh := lt_of_le_of_lt (le_max_right _ _) large
  obtain ⟨B,off,wrong⟩ := (M goal.1 n).force_error s.data n cheap
  refine ⟨⟨max n (M goal.1 n).ceiling,B⟩, lt_of_lt_of_le fresh (le_max_left _ _),
    fun m le => off m (ne_of_lt (lt_of_le_of_lt le fresh)), n,
    lt_of_le_of_lt (le_max_left _ _) large,le_max_left _ _,le_max_right _ _,wrong⟩

/-- Every previously chosen finite prefix can be retained. Pick a stage
for each (machine, lower bound) pair. The final oracle agrees with that
stage on the machine's full tree and on its target slice. -/
theorem diagonal_from (M : Family K) (small : Small M) (seed : Oracle K) (limit : ℕ) :
    ∃ A : Oracle K, (∀ m ≤ limit, A m = seed m) ∧
      ∀ i d : ℕ, ∃ n > d, (M i n).run A ≠ (A n).label := by
  choose next progress using advance M small
  let seq : ℕ → Stage K := Nat.rec ⟨limit,seed⟩ (fun j s => next (Nat.unpair j) s)
  have grows (j : ℕ) : step M (Nat.unpair j) (seq j) (seq (j+1)) :=
    progress (Nat.unpair j) (seq j)
  have big (j : ℕ) : j ≤ (seq j).cut := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (grows j).1)
  have keep (i j : ℕ) (le : i ≤ j) (m : ℕ) (fixed : m ≤ (seq i).cut) :
      m ≤ (seq j).cut ∧ (seq j).data m = (seq i).data m := by
    induction le with
    | refl => exact ⟨fixed,rfl⟩
    | @step j _ ih =>
      exact ⟨ih.1.trans (grows j).1.le,((grows j).2.1 m ih.1).trans ih.2⟩
  let A : Oracle K := fun m => (seq m).data m
  have frozen (j m : ℕ) (le : m ≤ (seq j).cut) : A m = (seq j).data m := by
    rcases le_total m j with early | late
    · exact (keep m j early m (big m)).2.symm
    · exact (keep j m late m le).2
  refine ⟨A, frozen 0, fun i d => ?_⟩
  let j := Nat.pair i d
  have achieved : step M (i,d) (seq j) (seq (j+1)) := by
    have s := grows j
    rw [show Nat.unpair j = (i,d) from Nat.unpair_pair _ _] at s
    exact s
  obtain ⟨n,large,hit,bound,wrong⟩ := achieved.2.2
  refine ⟨n,large,?_⟩
  have runEq := (M i n).preserved A (seq (j+1)).data
    (fun m le => frozen (j+1) m (le.trans bound))
  rw [runEq,frozen (j+1) n hit]
  exact wrong

/-- The same oracle defeats each listed machine at infinitely many
lengths for every odd Cauchy anchor, including the original K15 mask.
Each target also has a short existential--universal description. -/
theorem diagonal (M : Family K) (small : Small M) :
    ∃ A : Oracle K, ∀ i d : ℕ, ∃ n > d,
      let T := panel (A n).label (A n).word
      (¬ ((M i n).run A = true ↔ ShortSpec T)) ∧
      (¬ ((M i n).run A = true ↔ ∃ w, T origin origin w = true)) ∧
      ∀ f : Filling, Weave.OddCube.Odd f →
        ¬ ((M i n).run A = true ↔ LocalNatural.total f (project T) = 1) := by
  obtain ⟨seed⟩ := initial_oracle K
  obtain ⟨A,_,all⟩ := diagonal_from M small seed 0
  refine ⟨A,fun i d => ?_⟩
  obtain ⟨n,large,wrong⟩ := all i d
  refine ⟨n,large,?_⟩
  dsimp only
  have no : ¬ ((M i n).run A = true ↔ (A n).label = true) :=
    fun h => wrong (Bool.eq_iff_iff.mpr h)
  exact ⟨fun h => no (h.trans (short_panel _ _)),fun h => no (h.trans (read_one_cell _ _)),
    fun _ hf h => no (h.trans (outcome hf _ _))⟩

private theorem square_bound {k : ℕ} (big : 6 ≤ k) : (k+1)*(k+1) ≤ 2^k := by
  have grow (j : ℕ) (large : 6 ≤ j) (ih : (j+1)*(j+1) ≤ 2^j) :
      (j+1+1)*(j+1+1) ≤ 2^(j+1) := by
    rw [Nat.pow_succ 2 j]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    have four : 2*2 ≤ j*j := Nat.mul_le_mul (by omega) (by omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  induction big with
  | refl => decide
  | @step j large ih => exact grow j large ih

omit [∀ i, Field (K i)] in
/-- A power-of-two input suffices beyond every requested cutoff.
The polynomial parameters belong to the algorithm being diagonalized. -/
theorem poly_small (M : Family K)
    (clock : ∀ i, ∃ c d : ℕ, ∀ n, (M i n).depth ≤ c * (n+1)^d) :
    Small M := by
  intro i bound
  obtain ⟨c,d,h⟩ := clock i
  let k := bound + c + d + 6
  have sq := square_bound (k:=k) (by unfold k; omega)
  have le : c + (k+1)*d ≤ (k+1)*(d+1) := by
    rw [Nat.mul_succ]
    unfold k
    omega
  have gap : c + (k+1)*d < 2^k := lt_of_lt_of_le (lt_of_le_of_lt le
    (Nat.mul_lt_mul_of_pos_left (by unfold k; omega) (Nat.succ_pos _))) sq
  have big : k < 2^k := Nat.lt_two_pow_self
  have next : 2^k + 1 ≤ (2:ℕ)^(k+1) := by rw [Nat.pow_succ 2 k]; omega
  refine ⟨2^k,lt_of_le_of_lt (by unfold k; omega) big, lt_of_le_of_lt (h _) ?_⟩
  calc
    _ ≤ 2^c * (2^(k+1))^d :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left next d)
    _ = 2^(c+(k+1)*d) := by rw [Nat.pow_add 2 c ((k+1)*d),Nat.pow_mul]
    _ < 2^(2^k) := Nat.pow_lt_pow_right (by decide) gap

theorem polynomial (M : Family K)
    (clock : ∀ i, ∃ c d : ℕ, ∀ n, (M i n).depth ≤ c * (n+1)^d) :
    ∃ A : Oracle K, ∀ i d : ℕ, ∃ n > d,
      let T := panel (A n).label (A n).word
      (¬ ((M i n).run A = true ↔ ShortSpec T)) ∧
      (¬ ((M i n).run A = true ↔ ∃ w, T origin origin w = true)) ∧
      ∀ f : Filling, Weave.OddCube.Odd f →
        ¬ ((M i n).run A = true ↔ LocalNatural.total f (project T) = 1) :=
  diagonal M (poly_small M clock)

end
end BarrierRoundTrip.OracleDiagonal

#print axioms BarrierRoundTrip.OracleDiagonal.Tree.run_bit
#print axioms BarrierRoundTrip.OracleDiagonal.Tree.run_focus
#print axioms BarrierRoundTrip.OracleDiagonal.Tree.preserved
#print axioms BarrierRoundTrip.OracleDiagonal.Tree.focus_depth
#print axioms BarrierRoundTrip.OracleDiagonal.Tree.force_error
#print axioms BarrierRoundTrip.OracleDiagonal.diagonal_from
#print axioms BarrierRoundTrip.OracleDiagonal.diagonal
#print axioms BarrierRoundTrip.OracleDiagonal.poly_small
#print axioms BarrierRoundTrip.OracleDiagonal.polynomial
