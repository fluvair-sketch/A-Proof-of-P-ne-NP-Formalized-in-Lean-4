import Mathlib.Data.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Finite exclusion for one verifier

`X` is the input type, `W x` the type of well-formed candidates at `x`, and `A` a type
of selector programs. We keep the verifier `R` and the interpretation `run` fixed.

The compactness argument uses an ultrafilter on the actual inputs. It does not require
any closure property of the programs. The step from absence of a solver to simultaneous
failure does require such a property; `CheckedBranching` makes it explicit. Neither step
establishes a lower bound for any particular verifier or complexity class.
-/

namespace PNP.FiniteExclusion

universe u v w t

variable {X : Type u} {W : X → Type v} {A : Type w}

/-- A solvable input has an actual accepted candidate. -/
def language (R : (x : X) → W x → Prop) : Set X :=
  {x | ∃ w, R x w}

/-- The complement of the success set of a total selector. -/
def failureSet (R : (x : X) → W x → Prop) (f : (x : X) → W x) : Set X :=
  {x | ¬ R x (f x)}

/-- Correctness is required only on solvable inputs. -/
def Solves (R : (x : X) → W x → Prop) (f : (x : X) → W x) : Prop :=
  ∀ x ∈ language R, R x (f x)

/-- One solvable input defeats every member of the given finite family.
The input and its witness may change when the family changes. -/
def FiniteFailure (R : (x : X) → W x → Prop) (run : A → (x : X) → W x) : Prop :=
  ∀ F : Finset A, ∃ x ∈ language R, ∀ a ∈ F, x ∈ failureSet R (run a)

/-- The same ultrafilter contains the solvable inputs and each individual failure set.
There is no assertion that their infinite intersection contains an input. -/
structure IsExcluding (R : (x : X) → W x → Prop) (run : A → (x : X) → W x)
    (ξ : Ultrafilter X) : Prop where
  language_mem : language R ∈ ξ
  failure_mem (a : A) : failureSet R (run a) ∈ ξ

variable {R : (x : X) → W x → Prop} {run : A → (x : X) → W x}

/-- Index the counterexamples by finite families ordered by inclusion. Extend the tail
filter on this directed set, then push it forward along the chosen counterexamples. -/
theorem FiniteFailure.exists_ultrafilter (h : FiniteFailure R run) :
    ∃ ξ : Ultrafilter X, IsExcluding R run ξ := by
  let x : Finset A → X := fun F => Classical.choose (h F)
  have hx (F : Finset A) : x F ∈ language R ∧ ∀ a ∈ F, x F ∈ failureSet R (run a) :=
    Classical.choose_spec (h F)
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.atTop : Filter (Finset A))
  refine ⟨U.map x, ?_, ?_⟩
  · change ∀ᶠ F in (U : Filter (Finset A)), x F ∈ language R
    exact Filter.Eventually.of_forall fun F => (hx F).1
  · intro a
    change ∀ᶠ F in (U : Filter (Finset A)), x F ∈ failureSet R (run a)
    have ha := Filter.Eventually.filter_mono hU (Filter.eventually_finset_mem_atTop a)
    exact ha.mono fun F hF => (hx F).2 a hF

/-- Intersect only finitely many failure sets with the language. Properness gives one
standard input in the intersection, including when the family is empty. -/
theorem IsExcluding.finiteFailure {ξ : Ultrafilter X} (h : IsExcluding R run ξ) :
    FiniteFailure R run := by
  intro F
  have hL : language R ∈ (ξ : Filter X) := h.language_mem
  have hF : (⋂ a ∈ F, failureSet R (run a)) ∈ (ξ : Filter X) :=
    (Filter.biInter_finset_mem F).mpr fun a _ => h.failure_mem a
  obtain ⟨x, hx, hfail⟩ := Filter.nonempty_of_mem (Filter.inter_mem hL hF)
  exact ⟨x, hx, Set.mem_iInter₂.mp hfail⟩

/-- Compactness for the failure sets, independent of any computational assumptions. -/
theorem finiteFailure_iff_exists_ultrafilter :
    FiniteFailure R run ↔ ∃ ξ : Ultrafilter X, IsExcluding R run ξ :=
  ⟨FiniteFailure.exists_ultrafilter, fun ⟨_, h⟩ => h.finiteFailure⟩

/-- If a program can be tailored to each solvable input, the excluding point cannot
be any single standard input. This hypothesis need not give one uniform solver. -/
theorem IsExcluding.ne_pure {ξ : Ultrafilter X} (h : IsExcluding R run ξ)
    (hlocal : ∀ x ∈ language R, ∃ a, R x (run a x)) (x : X) : ξ ≠ pure x := by
  intro heq
  subst ξ
  obtain ⟨a, ha⟩ := hlocal x (Ultrafilter.mem_pure.mp h.language_mem)
  have hbad : x ∈ failureSet R (run a) := Ultrafilter.mem_pure.mp (h.failure_mem a)
  exact hbad ha

/-- A singleton family already rules out a solver. -/
theorem FiniteFailure.no_solver (h : FiniteFailure R run) :
    ¬ ∃ a, Solves R (run a) := by
  rintro ⟨a, ha⟩
  obtain ⟨x, hx, hfail⟩ := h {a}
  exact hfail a (Finset.mem_singleton_self a) (ha x hx)

/-! ## Compiling a finite family into one selector -/

variable {T : Type t} {test : T → X → Bool}

/-- `T` consists of available Boolean tests. Checking a program's own output must give
such a test, and branching on such a test must give a program in `A`. The fallback
keeps the result total even for an empty list. No test of membership in `language R`
is assumed, and no arbitrary input-dependent choice of a program is allowed. -/
structure CheckedBranching (R : (x : X) → W x → Prop) (run : A → (x : X) → W x)
    (test : T → X → Bool) where
  fallback : A
  check : A → T
  check_spec (a : A) (x : X) : test (check a) x = true ↔ R x (run a x)
  branch : T → A → A → A
  branch_spec (b : T) (a d : A) (x : X) :
    run (branch b a d) x = if test b x = true then run a x else run d x

namespace CheckedBranching

/-- A fixed list is compiled before seeing the input. The first verified output wins. -/
def merge (c : CheckedBranching R run test) : List A → A
  | [] => c.fallback
  | a :: rest => c.branch (c.check a) a (merge c rest)

/-- A checked branch takes the union of success sets, not the intersection of graphs. -/
theorem checked_success (c : CheckedBranching R run test) (a d : A) (x : X) :
    R x (run (c.branch (c.check a) a d) x) ↔ R x (run a x) ∨ R x (run d x) := by
  rw [c.branch_spec]
  by_cases ha : test (c.check a) x = true
  · rw [if_pos ha]
    exact ⟨Or.inl, fun _ => (c.check_spec a x).mp ha⟩
  · rw [if_neg ha]
    have hbad : ¬ R x (run a x) := mt (c.check_spec a x).mpr ha
    exact ⟨Or.inr, fun h => h.resolve_left hbad⟩

/-- The combined program succeeds exactly where a listed program or the fallback
succeeds. Successful programs need not produce the same candidate. -/
theorem merge_success_iff (c : CheckedBranching R run test) (l : List A) (x : X) :
    R x (run (c.merge l) x) ↔ (∃ a ∈ l, R x (run a x)) ∨ R x (run c.fallback x) := by
  induction l with
  | nil => simp [merge]
  | cons a l ih =>
    rw [merge, c.checked_success, ih, List.exists_mem_cons_iff, or_assoc]

/-- Any enumeration of a finite cover works. The enumeration is independent of `x`. -/
theorem solves_of_finite_cover (c : CheckedBranching R run test) (F : Finset A)
    (hcover : ∀ x ∈ language R, ∃ a ∈ F, R x (run a x)) :
    Solves R (run (c.merge F.toList)) := by
  intro x hx
  obtain ⟨a, ha, hs⟩ := hcover x hx
  exact (c.merge_success_iff F.toList x).mpr (Or.inl ⟨a, Finset.mem_toList.mpr ha, hs⟩)

end CheckedBranching

/-- Only the forward implication uses the program-level closure assumptions. -/
theorem no_solver_iff_finiteFailure (c : CheckedBranching R run test) :
    (¬ ∃ a, Solves R (run a)) ↔ FiniteFailure R run := by
  constructor
  · intro hno F
    by_contra hF
    refine hno ⟨c.merge F.toList, c.solves_of_finite_cover F ?_⟩
    intro x hx
    by_contra hnone
    exact hF ⟨x, hx, fun a ha hs => hnone ⟨a, ha, hs⟩⟩
  · exact FiniteFailure.no_solver

/-- Finite exclusion: for one fixed verifier and a class closed under checked branching,
absence of a uniform solver is equivalent to exclusion at one common ultrafilter. -/
theorem finite_exclusion (c : CheckedBranching R run test) :
    (¬ ∃ a, Solves R (run a)) ↔ ∃ ξ : Ultrafilter X, IsExcluding R run ξ :=
  (no_solver_iff_finiteFailure c).trans finiteFailure_iff_exists_ultrafilter

end PNP.FiniteExclusion
