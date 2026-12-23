import PoolData

/-! Every removal preserves an available continuation provided that the
policy never deletes the only live slot. Slots can hold equal words. -/
namespace SecondExchange
open LivePairs FixedTests Complexity
open scoped Classical
variable {m k n : ℕ} {q : Query} {d : Policy m}

private theorem below_child {p : List Bool} (h : Below q n p) (b : Bool) :
    Below q (n+1) (p ++ [b]) :=
  ⟨h.1.trans (List.prefix_append _ _), by simp [h.2]⟩

private theorem kept (s : Safe k d q) (p : Pool m) (z : List Bool)
    (legal : Legal q (join p z))
    (live : (∃ i, yes (q.1, p i)) ∨ yes (q.1, z)) :
    ∃ i, yes (q.1, trim k d (packed q) p z i) := by
  let cut := d (obs k (packed q) (join p z))
  have someLive : ∃ i, yes (q.1, join p z i) := by
    rcases live with ⟨i,h⟩ | h
    · exact ⟨some i,h⟩
    · exact ⟨none,h⟩
  by_contra lost
  have only (j : Slot m) (h : yes (q.1, join p z j)) : j = cut := by
    cases j with
    | some i =>
      by_contra ne
      apply lost
      refine ⟨i,?_⟩
      rw [trim, ite_eq_right (Ne.symm ne)]
      exact h
    | none =>
      cases e : cut with
      | none => rfl
      | some i =>
        exfalso
        apply lost
        refine ⟨i,?_⟩
        rw [trim, ite_eq_left e]
        exact h
  obtain ⟨i,hi⟩ := someLive
  apply s _ legal
  intro j
  exact ⟨only j, fun e => ((only i hi).trans e.symm) ▸ hi⟩

/-- The partially processed layer contains the false children and precisely
the true children already submitted, subject to the deletions made so far. -/
private theorem sweep_invariant (s : Safe k d q) (p : Pool m)
    (bounds : ∀ i, Below q n (p i)) (room : n < q.1.length+1) (js : List (Fin m)) :
    (∀ i, Below q (n+1) (sweep k d (packed q) p js i)) ∧
    ((∃ i, yes (q.1,p i ++ [false])) ∨ (∃ j ∈ js, yes (q.1,p j ++ [true])) →
      ∃ i, yes (q.1, sweep k d (packed q) p js i)) := by
  induction js with
  | nil =>
    refine ⟨fun i => below_child (bounds i) false, ?_⟩
    rintro (h | ⟨_,bad,_⟩)
    · exact h
    · cases bad
  | cons j js ih =>
    rw [sweep]
    have newWord := below_child (bounds j) true
    constructor
    · intro i
      unfold trim
      split
      · exact newWord
      · exact ih.1 i
    · intro h
      apply kept s
      · refine ⟨n+1,room,?_⟩
        rintro (_|i)
        · exact newWord
        · exact ih.1 i
      · rcases h with old | ⟨i,mem,ok⟩
        · exact Or.inl (ih.2 (Or.inl old))
        · rcases List.mem_cons.mp mem with eq|prev
          · exact Or.inr (eq ▸ ok)
          · exact Or.inl (ih.2 (Or.inr ⟨i,prev,ok⟩))

private theorem layers (hm : 0 < m) (live : yes q) (s : Safe k d q)
    (t : ℕ) (bound : q.2.length+t ≤ q.1.length+1) :
    let p := (layer k d (packed q))^[t] (initialPool m (packed q))
    (∀ i, Below q (q.2.length+t) (p i)) ∧ ∃ i, yes (q.1,p i) := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero_apply, initialPool, packed, pairSnd_pair, Nat.add_zero]
    exact ⟨fun _ => ⟨List.prefix_rfl, rfl⟩, ⟨⟨0,hm⟩,live⟩⟩
  | succ t ih =>
    obtain ⟨bounds,i,ok⟩ := ih (by omega)
    have next := sweep_invariant s _ bounds (by omega) (List.finRange m)
    simp only [Function.iterate_succ_apply', Nat.add_succ]
    refine ⟨next.1, next.2 ?_⟩
    rcases SolverImage.children (x := q.1) ok (by rw [(bounds i).2]; omega) with left | right
    · exact Or.inl ⟨i,left⟩
    · exact Or.inr ⟨i,by simp,right⟩

/-- At the length cap an extendable prefix is itself a witness. -/
theorem solve {m : ℕ} (hm : 0 < m) (k : ℕ) (d : Policy m) (q : Query)
    (live : yes q) (s : Safe k d q) :
    ∃ i, Follow.Ext q (result k d (packed q) i) := by
  have cap : q.2.length ≤ q.1.length+1 := by
    obtain ⟨w,hw,pre⟩ := live
    exact pre.length_le.trans (SAT.ThreeSAT.witness_length_le _ _ hw)
  have len : q.2.length + depth (packed q) = q.1.length+1 := by
    simp only [depth, packed, pairFst_pair, pairSnd_pair]
    omega
  obtain ⟨bounds,i,ok⟩ := layers hm live s _ len.le
  refine ⟨i,?_,(bounds i).1⟩
  by_contra bad
  exact LocalExit.cap_dead (q := (q.1,result k d (packed q) i))
    ((bounds i).2.trans len).ge bad ok

end SecondExchange

#print axioms SecondExchange.solve
