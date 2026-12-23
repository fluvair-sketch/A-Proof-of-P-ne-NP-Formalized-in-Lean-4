import LossPalette

/-! # Returning to exactly the same color after correction

A bundle at a start x has one edge for every slot i. Each edge can have
its own strategy and first loss. Its target is the corrected start. We
allow skips, but every skipped part must be an actual chain of edges.
-/
namespace ReturnTree
open scoped Classical
noncomputable section
variable {X C I : Type}

abbrev Step (X C I : Type) := X → C → I → X → Prop

def full (E : Step X C I) : ℕ → X → Prop
  | 0, _ => True
  | n+1, x => ∃ c, ∀ i, ∃ y, E x c i y ∧ full E n y

inductive skip (E : Step X C I) : X → X → Prop where
  | here (x) : skip E x x
  | go {x y z c i} : E x c i y → skip E y z → skip E x z

def fan (E : Step X C I) (c : C) : ℕ → X → Prop
  | 0, _ => True
  | n+1, x => ∃ z, skip E x z ∧ ∀ i, ∃ y, E z c i y ∧ fan E c n y

theorem prepend {E : Step X C I} {x y : X} {c b : C} {i : I} {n : ℕ}
    (h : E x b i y) (tree : fan E c n y) : fan E c n x := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨z,s,t⟩ := tree
    exact ⟨z,skip.go h s,t⟩

/-- The threshold is additive over colors, not exponential in the number
of paths. This is a branching conclusion, not a chain pigeonhole bound. -/
theorem quota [Fintype C] (E : Step X C I) (n : ℕ) (x : X) (atRoot : full E n x)
    (q : C → ℕ) (large : (∑ c, q c) < n) : ∃ c, fan E c (q c+1) x := by
  induction n generalizing x q with
  | zero => omega
  | succ n ih =>
    obtain ⟨b,kids⟩ := atRoot
    by_cases z : q b=0
    · refine ⟨b,?_⟩;rw [z]
      refine ⟨x,skip.here _,fun i => ?_⟩
      obtain ⟨y,e,_⟩ := kids i
      exact ⟨y,e,trivial⟩
    let p := fun c => q c - if c=b then 1 else 0
    have eq : (∑ c, p c) + 1 = ∑ c, q c := by
      calc
        _ = ∑ c, (p c + if c=b then 1 else 0) := by rw [Finset.sum_add_distrib];simp
        _ = _ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases a : c=b
          · subst c;simp only [p,ite_true];omega
          · simp [p,a]
    have budget : (∑ c, p c) < n := by omega
    by_contra! miss
    apply miss b
    refine ⟨x,skip.here _,fun i => ?_⟩
    obtain ⟨y,e,t⟩ := kids i
    obtain ⟨c,sub⟩ := ih y t p budget
    by_cases h : c=b
    · subst c
      have back : p b + 1 = q b := by simp only [p,ite_true];omega
      rw [back] at sub;exact ⟨y,e,sub⟩
    · have same : p c = q c := by simp [p,h]
      rw [same] at sub
      exact (miss c (prepend e sub)).elim

theorem repeated [Fintype C] (E : Step X C I) (x : X) (m : ℕ)
    (tree : full E (Fintype.card C*m + 1) x) : ∃ c, fan E c (m+1) x := by
  have h := quota E _ _ tree (fun _ => m) (by simp)
  exact h

/-- Every available policy at a failing root supplies a real corrected
continuation of the previous depth. Hence the FULL tree exists. -/
theorem restart {Y : Type} (E : Step X C I) (x : X) (w : LossPalette.Run C I Y)
    (n : ℕ) (bad : ∀ d, ¬ w.wins d)
    (reset : ∀ c i d t, LossPalette.marks w c i d t → ∃ y, E x c i y ∧ full E n y) :
    full E (n+1) x := by
  obtain ⟨c,all⟩ := LossPalette.spectrum w bad
  refine ⟨c,fun i => ?_⟩
  obtain ⟨d,t,h⟩ := all i
  exact reset _ _ _ _ h
end
end ReturnTree
