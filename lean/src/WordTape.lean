import MobiusEndpoint

/-!
# Strictly ordered tapes of bounded words

The empty word and all shorter words occur alongside the words of maximum
length. Only indices below the tape size participate in the ordering.
-/

namespace WordTape

open PNP.PrefixLanguage (Word)

structure Order where
  lt : Word → Word → Prop
  irr : ∀ x, ¬ lt x x
  flip : ∀ x y, x ≠ y → (lt x y ↔ ¬ lt y x)
  tr : ∀ x y z, lt x y → lt y z → lt x z

structure Tape (o : Order) (m : ℕ) where
  size : ℕ
  word : ℕ → Word
  len : ∀ i, i < size → (word i).length ≤ m
  cover : ∀ w : Word, w.length ≤ m → ∃ i < size, word i = w
  sorted : ∀ i j, i < j → j < size → o.lt (word i) (word j)
  bound : size < 2 ^ (m + 1)

private def allWords : ℕ → List Word
  | 0 => [[]]
  | m + 1 => [] :: ((allWords m).map (false :: ·) ++ (allWords m).map (true :: ·))

private theorem mem_allWords (m : ℕ) (w : Word) :
    w ∈ allWords m ↔ w.length ≤ m := by
  induction m generalizing w with
  | zero => cases w <;> simp [allWords]
  | succ m ih =>
    cases w with
    | nil => simp [allWords]
    | cons b w => cases b <;> simp [allWords, List.mem_map, ih]

private theorem nodup_allWords (m : ℕ) : (allWords m).Nodup := by
  induction m with
  | zero => simp [allWords]
  | succ m ih =>
    have tagged (b : Bool) : ((allWords m).map (b :: ·)).Nodup := by
      refine List.Nodup.map ?_ ih
      intro x y h
      exact (List.cons.inj h).2
    rw [allWords, List.nodup_cons, List.nodup_append]
    refine ⟨?_, tagged false, tagged true, ?_⟩
    · simp [List.mem_map]
    · intro x hx y hy
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
      simp

private theorem length_allWords (m : ℕ) :
    (allWords m).length + 1 = 2 ^ (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [allWords, List.length_cons, List.length_append, List.length_map, List.length_map,
      Nat.pow_succ 2 (m + 1)]
    omega

/-- Sort by the non-strict comparison, then exclude ties using the enumeration. -/
private theorem sortedWords (o : Order) (m : ℕ) :
    ∃ xs : List Word, xs.Perm (allWords m) ∧ xs.Pairwise o.lt := by
  classical
  let cmp : Word → Word → Bool := fun a b => decide (¬ o.lt b a)
  have htrans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    intro a b c
    simp only [cmp, decide_eq_true_eq]
    intro hab hbc hca
    by_cases heq : a = b
    · subst b
      exact hbc hca
    · exact hbc (o.tr c a b hca ((o.flip a b heq).mpr hab))
  have htotal : ∀ a b, (cmp a b || cmp b a) = true := by
    intro a b
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    by_cases h : o.lt b a
    · exact Or.inr fun hab => o.irr a (o.tr a b a hab h)
    · exact Or.inl h
  let xs := (allWords m).mergeSort cmp
  have hp : xs.Perm (allWords m) := List.mergeSort_perm _ _
  have hs : xs.Pairwise (fun a b => cmp a b = true) :=
    List.pairwise_mergeSort htrans htotal _
  have hn : xs.Pairwise (· ≠ ·) := hp.nodup_iff.mpr (nodup_allWords m)
  refine ⟨xs, hp, List.pairwise_iff_getElem.mpr ?_⟩
  intro i j hi hj hij
  have hne := List.pairwise_iff_getElem.mp hn i j hi hj hij
  apply (o.flip _ _ hne).mpr
  simpa only [cmp, decide_eq_true_eq] using List.pairwise_iff_getElem.mp hs i j hi hj hij

theorem exists_tape (o : Order) (m : ℕ) : Nonempty (Tape o m) := by
  obtain ⟨xs, hp, hs⟩ := sortedWords o m
  have hmem (w : Word) : w ∈ xs ↔ w.length ≤ m :=
    hp.mem_iff.trans (mem_allWords m w)
  let word (i : ℕ) : Word := if h : i < xs.length then xs[i] else []
  have hword (i : ℕ) (hi : i < xs.length) : word i = xs[i] := by
    simp only [word, dite_eq_left hi]
  refine ⟨⟨xs.length, word, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    rw [hword i hi]
    exact (hmem _).mp (List.getElem_mem hi)
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem w).mpr hw)
    exact ⟨i, hi, hword i hi⟩
  · intro i j hij hj
    have hi := Nat.lt_trans hij hj
    rw [hword i hi, hword j hj]
    exact List.pairwise_iff_getElem.mp hs i j hi hj hij
  · rw [hp.length_eq, ← length_allWords m]
    exact Nat.lt_succ_self _

noncomputable def tape (o : Order) (m : ℕ) : Tape o m :=
  Classical.choice (exists_tape o m)

theorem Tape.index_lt {o m} (t : Tape o m) {i j} (hi : i < t.size) (hj : j < t.size) :
    o.lt (t.word j) (t.word i) ↔ j < i := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy j i with hji | heq | hij
    · exact hji
    · subst j
      exact (o.irr _ h).elim
    · exact (o.irr _ (o.tr _ _ _ h (t.sorted i j hij hj))).elim
  · exact fun hji => t.sorted j i hji hi

end WordTape
