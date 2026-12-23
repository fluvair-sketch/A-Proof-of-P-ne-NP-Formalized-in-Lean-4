import CrossEndpoint

/-!
# A fixed answer dictionary for indefinitely many challenges

The dictionary is chosen before the challenger and the clock. Only the witnesses in
`X` may change with the finite history. In particular, no compactness of `X` and no
realization of the whole infinite dictionary by an object of `X` are assumed.
-/

namespace Adversary

open Filter

/-- One pair of opposite labels agrees on the entire finite set of tests. -/
def Mixed (X : Type) (L : X → Bool) (T : Set (X → Bool)) : Prop :=
  ∀ s : Finset ↥T, ∃ x y : X, L x = true ∧ L y = false ∧
    ∀ t : ↥T, t ∈ s → t.val x = t.val y

/-- Both labels are still possible after answering every test in `s` according to `d`. -/
def Supports (X : Type) (L : X → Bool) (T : Set (X → Bool))
    (d : ↥T → Bool) (s : Finset ↥T) : Prop :=
  ∃ x y : X, L x = true ∧ L y = false ∧
    ∀ t : ↥T, t ∈ s → t.val x = d t ∧ t.val y = d t

/-- One dictionary works for every finite history, including the empty history. -/
def Loom (X : Type) (L : X → Bool) (T : Set (X → Bool)) : Prop :=
  ∃ d : ↥T → Bool, ∀ s : Finset ↥T, Supports X L T d s

/-- Compactness on the directed set of finite test families. The same ultrafilter
selects every bit, so any finite set of selected bits holds simultaneously. -/
theorem mixed_iff_loom (X : Type) (L : X → Bool) (T : Set (X → Bool)) :
    Mixed X L T ↔ Loom X L T := by
  classical
  constructor
  · intro h
    unfold Mixed at h
    obtain ⟨x, hx⟩ := Classical.skolem.mp h
    obtain ⟨y, hxy⟩ := Classical.skolem.mp hx
    obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset ↥T))
    have stable (t : ↥T) : ∃ b : Bool, ∀ᶠ a in U, t.val (x a) = b := by
      rcases U.em (fun a => t.val (x a) = true) with ht | ht
      · exact ⟨true, ht⟩
      · refine ⟨false, ht.mono ?_⟩
        intro a ha
        cases e : t.val (x a) with
        | false => rfl
        | true => exact (ha e).elim
    obtain ⟨d, hd⟩ := Classical.skolem.mp stable
    refine ⟨d, ?_⟩
    intro s
    have bits : ∀ᶠ a in U, ∀ t : ↥T, t ∈ s → t.val (x a) = d t := by
      apply (eventually_all_finset s).mpr
      exact fun t _ => hd t
    have cover := (eventually_finset_atTop_subset s).filter_mono hU
    obtain ⟨a, hsa, ha⟩ := (cover.and bits).exists
    obtain ⟨hx, hy, he⟩ := hxy a
    exact ⟨x a, y a, hx, hy, fun t ht =>
      ⟨ha t ht, (he t (hsa ht)).symm.trans (ha t ht)⟩⟩
  · rintro ⟨d, hd⟩ s
    obtain ⟨x, y, hx, hy, he⟩ := hd s
    exact ⟨x, y, hx, hy, fun t ht => (he t ht).1.trans (he t ht).2.symm⟩

/-- At each tick the challenger sees the clock and the full transcript, newest first.
It may repeat a test, choose a new one, or idle (`none`), even when `T` is empty.
The stored list needs only the tests: `d` reconstructs all prior replies. -/
def asked {X : Type} {T : Set (X → Bool)} (d : ↥T → Bool)
    (C : ℕ → List (↥T × Bool) → Option ↥T) : ℕ → List ↥T
  | 0 => []
  | n + 1 =>
    let prev := asked d C n
    (C n (prev.map fun t => (t, d t))).toList ++ prev

private theorem askedAt {X : Type} {T : Set (X → Bool)} (d : ↥T → Bool)
    (C : ℕ → List (↥T × Bool) → Option ↥T) (t : ↥T) {i n : ℕ}
    (hi : i < n) (hc : ∀ h, C i h = some t) : t ∈ asked d C n := by
  induction n with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rw [asked]
    apply List.mem_append.mpr
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hlt
    · subst i
      left
      rw [hc]
      exact List.mem_singleton.mpr rfl
    · exact .inr (ih hlt)

/-- Exact clocked formulation. The same `d` defeats every adaptive challenger at
all finite times. Conversely, nonadaptive schedules suffice to recover `Loom`. -/
theorem mixed_iff_adaptive (X : Type) (L : X → Bool) (T : Set (X → Bool)) :
    Mixed X L T ↔ ∃ d : ↥T → Bool,
      ∀ (C : ℕ → List (↥T × Bool) → Option ↥T) (n : ℕ),
        ∃ x y : X, L x = true ∧ L y = false ∧
          ∀ t : ↥T, t ∈ asked d C n → t.val x = d t ∧ t.val y = d t := by
  classical
  rw [mixed_iff_loom]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    intro C n
    obtain ⟨x, y, hx, hy, he⟩ := hd (asked d C n).toFinset
    exact ⟨x, y, hx, hy, fun t ht => he t (List.mem_toFinset.mpr ht)⟩
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    intro s
    obtain ⟨x, y, hx, hy, he⟩ := hd (fun i _ => s.toList[i]?) s.toList.length
    refine ⟨x, y, hx, hy, ?_⟩
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ht)
    refine he _ (askedAt d _ _ hi ?_)
    exact fun _ => List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩

/-- A finite adaptive reader. At a node the test answer determines the next subtree. -/
inductive Tree {X : Type} (T : Set (X → Bool)) where
  | leaf (verdict : Bool)
  | ask (t : ↥T) (yes no : Tree T)

/-- Run the reader on a real object. -/
def Tree.eval {X : Type} {T : Set (X → Bool)} : Tree T → X → Bool
  | .leaf b, _ => b
  | .ask t yes no, x => bif t.val x then Tree.eval yes x else Tree.eval no x

/-- Both subtrees contribute to the finite support, regardless of the path taken. -/
theorem Tree.finite_support {X : Type} {T : Set (X → Bool)} (q : Tree T) :
    ∃ s : Finset ↥T, ∀ x y : X, (∀ t : ↥T, t ∈ s → t.val x = t.val y) →
      q.eval x = q.eval y := by
  classical
  induction q with
  | leaf b => exact ⟨∅, fun _ _ _ => rfl⟩
  | ask t yes no ih₁ ih₀ =>
    obtain ⟨s, hs⟩ := ih₁
    obtain ⟨u, hu⟩ := ih₀
    refine ⟨insert t (s ∪ u), ?_⟩
    intro x y he
    have ht := he t (Finset.mem_insert_self _ _)
    have h₁ := hs x y fun v hv =>
      he v (Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl hv)))
    have h₀ := hu x y fun v hv =>
      he v (Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr hv)))
    simp only [Tree.eval, ht, h₁, h₀]

/-- Build a reader on a region `P` by splitting it along the remaining tests.
On an empty region either verdict works, so no inhabitant of `X` is needed. -/
private theorem synthesize {X : Type} {T : Set (X → Bool)} (L : X → Bool)
    (s : Finset ↥T) (P : X → Prop)
    (h : ∀ x y : X, P x → P y → (∀ t : ↥T, t ∈ s → t.val x = t.val y) → L x = L y) :
    ∃ q : Tree T, ∀ x : X, P x → q.eval x = L x := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    by_cases hp : ∃ x, P x
    · obtain ⟨x, hx⟩ := hp
      exact ⟨.leaf (L x), fun y hy => h x y hx hy fun t ht => (Finset.notMem_empty t ht).elim⟩
    · exact ⟨.leaf false, fun x hx => (hp ⟨x, hx⟩).elim⟩
  | insert t s _ ih =>
    have branch (b : Bool) : ∃ q : Tree T, ∀ x : X, P x ∧ t.val x = b → q.eval x = L x := by
      apply ih (fun x => P x ∧ t.val x = b)
      intro x y hx hy he
      apply h x y hx.1 hy.1
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hx.2.trans hy.2.symm
      · exact he v hv
    obtain ⟨yes, hy⟩ := branch true
    obtain ⟨no, hn⟩ := branch false
    refine ⟨.ask t yes no, ?_⟩
    intro x hx
    rw [Tree.eval]
    cases e : t.val x with
    | false => exact hn x ⟨hx, e⟩
    | true => exact hy x ⟨hx, e⟩

private theorem error_of_pair {X : Type} (L f : X → Bool) {x y : X}
    (hx : L x = true) (hy : L y = false) (he : f x = f y) :
    ∃ z : X, f z ≠ L z := by
  by_cases h : f x = L x
  · refine ⟨y, ?_⟩
    intro h'
    rw [h, h', hx, hy] at he
    cases he
  · exact ⟨x, h⟩

/-- No closure assumptions: a successful finite reader exists exactly when some
finite family of tests has no collision between the two labels. -/
theorem mixed_iff_no_tree (X : Type) (L : X → Bool) (T : Set (X → Bool)) :
    Mixed X L T ↔ ∀ q : Tree T, ∃ x : X, q.eval x ≠ L x := by
  classical
  constructor
  · intro h q
    obtain ⟨s, hs⟩ := q.finite_support
    obtain ⟨x, y, hx, hy, he⟩ := h s
    exact error_of_pair L q.eval hx hy (hs x y he)
  · intro h s
    by_contra hn
    have label (x y : X) (he : ∀ t : ↥T, t ∈ s → t.val x = t.val y) : L x = L y := by
      cases hx : L x <;> cases hy : L y
      · rfl
      · exact (hn ⟨y, x, hy, hx, fun t ht => (he t ht).symm⟩).elim
      · exact (hn ⟨x, y, hx, hy, he⟩).elim
      · rfl
    obtain ⟨q, hq⟩ := synthesize L s (fun _ => True) (fun x y _ _ => label x y)
    obtain ⟨x, hx⟩ := h q
    exact hx (hq x trivial)

/-- Every finite reader, including a constant leaf, denotes an allowed test. -/
def TreeClosed (X : Type) (T : Set (X → Bool)) : Prop :=
  ∀ q : Tree T, q.eval ∈ T

/-- The report is fixed across all nodes. Each query reads only that report,
and every Boolean decoding of the report is an allowed test. -/
theorem treeClosed_of_report (X : Type) (T : Set (X → Bool)) {R : Type*}
    (report : X → R)
    (read : ∀ t : ↥T, ∃ f : R → Bool, ∀ x, t.val x = f (report x))
    (decode : ∀ f : R → Bool, (fun x => f (report x)) ∈ T) :
    TreeClosed X T := by
  intro q
  have factor : ∃ f : R → Bool, ∀ x : X, q.eval x = f (report x) := by
    induction q with
    | leaf b => exact ⟨fun _ => b, fun _ => rfl⟩
    | ask t yes no ih₁ ih₀ =>
      obtain ⟨f, hf⟩ := read t
      obtain ⟨g, hg⟩ := ih₁
      obtain ⟨k, hk⟩ := ih₀
      refine ⟨fun r => bif f r then g r else k r, ?_⟩
      intro x
      rw [Tree.eval, hf x, hg x, hk x]
  obtain ⟨f, hf⟩ := factor
  have eq : q.eval = (fun x => f (report x)) := funext hf
  rw [eq]
  exact decode f

/-- Under tree closure, each individual test fails somewhere if and only if
each finite adaptive strategy fails somewhere. The input may depend on the strategy. -/
theorem no_test_iff_no_tree (X : Type) (L : X → Bool) (T : Set (X → Bool))
    (hc : TreeClosed X T) :
    (∀ t ∈ T, ∃ x : X, t x ≠ L x) ↔ ∀ q : Tree T, ∃ x : X, q.eval x ≠ L x := by
  constructor
  · exact fun h q => h q.eval (hc q)
  · intro h t ht
    let u : ↥T := ⟨t, ht⟩
    obtain ⟨x, y, hx, hy, he⟩ := (mixed_iff_no_tree X L T).mpr h {u}
    exact error_of_pair L t hx hy (he u (Finset.mem_singleton_self _))

/-- Membership in a tree-closed family is the exact obstruction to perpetual play. -/
theorem mixed_iff_not_mem (X : Type) (L : X → Bool) (T : Set (X → Bool))
    (hc : TreeClosed X T) : Mixed X L T ↔ L ∉ T := by
  classical
  rw [mixed_iff_no_tree, ← no_test_iff_no_tree X L T hc]
  constructor
  · intro h hl
    obtain ⟨x, hx⟩ := h L hl
    exact hx rfl
  · intro hn t ht
    by_contra h
    have he : t = L := by
      funext x
      by_contra hx
      exact h ⟨x, hx⟩
    apply hn
    rw [← he]
    exact ht

end Adversary
