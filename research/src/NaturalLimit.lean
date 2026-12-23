import ProjectedDensity

/-!
The truth-table input here has n+6 address bits. The first result rules
out every inverse-polynomial-in-table-length density threshold for the
existentially projected kernel test, even after restricting to a subset.
The decision-tree result concerns access to raw Boolean entries only.
-/
namespace NaturalLimit
open ProjectedDensity Weave.OddCube
open scoped Classical

private theorem square_below_pow {n : ℕ} (hn : 4 ≤ n) : n * n ≤ 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 3
    · subst n; decide
    have base := ih (by omega)
    have room : n * 4 ≤ n * n := Nat.mul_le_mul_left n (by omega)
    rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
    omega

theorem exponent (c n : ℕ) (h : c + 6 ≤ n) : 24 + c*(n+6) < 8*2^n := by
  have grow := square_below_pow (n:=n) (by omega)
  have base : 6*6 ≤ n*n := Nat.mul_le_mul (by omega) (by omega)
  have comp : c*(n+6) ≤ n*(2*n) := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_left_comm] at comp
  omega

variable {f : Filling}

theorem below (hf : Odd f) (c n : ℕ) (h : c + 6 ≤ n) :
    Fintype.card (Accepted f n) * 2^(c*(n+6)) < Fintype.card (Table n) := by
  have base := Nat.mul_le_mul_right (2^(c*(n+6))) (density_bound hf n)
  have strict := Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (a:=2) (by decide) (exponent c n h))
    (Fintype.card_pos (α:=Table n))
  rw [Nat.pow_add, ← Nat.mul_assoc] at strict
  rw [Nat.mul_right_comm (Fintype.card (Accepted f n))] at base
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt base strict)

theorem small (hf : Odd f) :
    ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Fintype.card (Accepted f n) * 2^(c*(n+6)) < Fintype.card (Table n) :=
  fun c => ⟨c+6,below hf c⟩

theorem small_subset (hf : Odd f) (P : ∀ n, Table n → Prop)
    (sub : ∀ n T, P n T → LocalNatural.total f (project T) = 1) :
    ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Fintype.card {T : Table n // P n T} * 2^(c*(n+6)) < Fintype.card (Table n) := by
  intro c
  refine ⟨c+6,fun n h => ?_⟩
  have bound : Fintype.card {T : Table n // P n T} ≤ Fintype.card (Accepted f n) :=
    Fintype.card_subtype_mono _ _ (sub n)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ bound) (below hf c n h)

theorem not_large (hf : Odd f) (P : ∀ n, Table n → Prop)
    (sub : ∀ n T, P n T → LocalNatural.total f (project T) = 1) :
    ¬ ∃ c N : ℕ, ∀ n ≥ N,
      Fintype.card (Table n) ≤ Fintype.card {T : Table n // P n T} * 2^(c*(n+6)) := by
  rintro ⟨c,N,h⟩
  obtain ⟨b,low⟩ := small_subset hf P sub c
  exact Nat.not_lt_of_ge (h (max N b) (le_max_left _ _)) (low _ (le_max_right _ _))

/-! A separate obstruction to usefulness, irrespective of density.
The path bound counts reads on one input, including repeated addresses. -/
inductive Tree (X : Type) where
  | leaf (answer : Bool)
  | ask (i : X) (next : Bool → Tree X)

namespace Tree
variable {X : Type}

def run : Tree X → (X → Bool) → Bool
  | .leaf b, _ => b
  | .ask i next, g => run (next (g i)) g

def calls : Tree X → (X → Bool) → ℕ
  | .leaf _, _ => 0
  | .ask i next, g => calls (next (g i)) g + 1

def depth : Tree X → ℕ
  | .leaf _ => 0
  | .ask _ next => max (depth (next false)) (depth (next true)) + 1

theorem calls_le (D : Tree X) (g : X → Bool) : D.calls g ≤ D.depth := by
  induction D with
  | leaf => exact Nat.le_refl _
  | ask i next ih =>
    rw [calls,depth]
    apply Nat.succ_le_succ
    cases g i with
    | false => exact (ih false).trans (le_max_left _ _)
    | true => exact (ih true).trans (le_max_right _ _)

/-- Values on the actual trace fix the result under adaptive re-evaluation. -/
theorem trace [DecidableEq X] (D : Tree X) (g : X → Bool) :
    ∃ S : Finset X, S.card ≤ D.calls g ∧
      ∀ h : X → Bool, (∀ i ∈ S, h i = g i) → D.run h = D.run g := by
  induction D with
  | leaf b => exact ⟨∅, Nat.le_refl _, fun _ _ => rfl⟩
  | ask i next ih =>
    obtain ⟨S,bound,fixes⟩ := ih (g i)
    refine ⟨insert i S,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ bound),?_⟩
    intro h agrees
    rw [run,run,agrees i (Finset.mem_insert_self _ _)]
    exact fixes h (fun j hj => agrees j (Finset.mem_insert_of_mem hj))

/-- Keeping just the ones along one accepting execution suffices. For
n-bit addresses the resulting Boolean function is a disjunction of
at most calls(g) equality tests on n bits. -/
theorem sparse_path [DecidableEq X] (D : Tree X) (g : X → Bool) (ok : D.run g = true) :
    ∃ S : Finset X, S.card ≤ D.calls g ∧ D.run (fun i => decide (i ∈ S)) = true := by
  obtain ⟨T,le,agree⟩ := trace D g
  let S := T.filter (fun i => g i = true)
  refine ⟨S,(Finset.card_filter_le _ _).trans le,Eq.trans (agree _ ?_) ok⟩
  intro i hi
  simp [S,hi]

theorem sparse [DecidableEq X] (D : Tree X) (ok : ∃ g, D.run g = true) :
    ∃ S : Finset X, S.card ≤ D.depth ∧ D.run (fun i => decide (i ∈ S)) = true := by
  obtain ⟨g,h⟩ := ok
  obtain ⟨S,le,p⟩ := sparse_path D g h
  exact ⟨S,le.trans (calls_le D g),p⟩

variable {n : ℕ}

/-- Each source point gives one minterm. Its n literals check one input
bit against a constant, i.e. either the bit itself or its negation. -/
def dnf (points : List (Witness n)) (x : Witness n) : Bool :=
  points.any fun y => (List.finRange n).all fun i => x i == y i

theorem dnf_eq (S : Finset (Witness n)) :
    dnf S.toList = fun x => decide (x ∈ S) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [dnf,List.any_eq_true,Finset.mem_toList,List.all_eq_true,
    List.mem_finRange,forall_true_left,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨y,m,e⟩
    exact (funext e).symm ▸ m
  · exact fun h => ⟨x,h,fun _ => rfl⟩

theorem dnf_accepts (D : Tree (Witness n)) (g : Witness n → Bool) (ok : D.run g = true) :
    ∃ points : List (Witness n), points.length ≤ D.calls g ∧
      points.length * n ≤ D.depth * n ∧ D.run (dnf points) = true := by
  obtain ⟨S,le,works⟩ := sparse_path D g ok
  refine ⟨S.toList, ?_⟩
  rw [Finset.length_toList,dnf_eq]
  exact ⟨le, Nat.mul_le_mul_right n (le.trans (calls_le D g)), works⟩
end Tree
end NaturalLimit

#print axioms NaturalLimit.small
#print axioms NaturalLimit.small_subset
#print axioms NaturalLimit.not_large
#print axioms NaturalLimit.Tree.sparse_path
#print axioms NaturalLimit.Tree.sparse
#print axioms NaturalLimit.Tree.dnf_accepts
