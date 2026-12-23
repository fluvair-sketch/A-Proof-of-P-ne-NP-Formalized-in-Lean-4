import RawTree
import RawWeight

/-!
Full signed mass forces the worst-case number of Boolean table queries
to equal the entire input cardinality. The induction allows adaptive
queries and any number of repeated addresses.
-/
namespace BarrierRoundTrip.Raw
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The path indicator p is insensitive to variables outside S.
At every leaf of a short tree at least one variable is still free. -/
private theorem gated (R : Tree X) (S : Finset X) (p : (X → Bool) → Bool)
    (reads : ∀ x ∉ S, ∀ t, p (toggle x t) = p t)
    (short : S.card + R.depth < Fintype.card X) :
    mass (fun t => p t && R.run t) = 0 := by
  induction R generalizing S p with
  | leaf b =>
    have size : S.card < (univ : Finset X).card := by
      rw [card_univ]
      exact lt_of_le_of_lt (Nat.le_add_right _ _) short
    obtain ⟨x,_,free⟩ := exists_mem_notMem_of_card_lt_card size
    apply cancel x
    intro t
    rw [Tree.run,Tree.run,reads x free]
  | ask x next ih =>
    let path (b : Bool) (t : X → Bool) := p t && (t x == b)
    have branch (b : Bool) : mass (fun t => path b t && (next b).run t) = 0 := by
      apply ih b (insert x S) (path b)
      · intro y off t
        have ne : y ≠ x := fun eq => off (eq ▸ mem_insert_self _ _)
        have away : y ∉ S := fun mem => off (mem_insert_of_mem mem)
        unfold path
        rw [reads y away]
        simp [toggle,Ne.symm ne]
      · have size := card_insert_le x S
        have budget := Tree.next_le x next b
        omega
    calc
      mass (fun t => p t && (Tree.ask x next).run t) =
          mass (fun t => path false t && (next false).run t) +
          mass (fun t => path true t && (next true).run t) := by
        unfold mass
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro t _
        cases h : t x <;> simp [Tree.run,path,h]
      _ = 0 := by rw [branch,branch,add_zero]

theorem shallow (R : Tree X) (short : R.depth < Fintype.card X) : mass R.run = 0 := by
  simpa using gated R ∅ (fun _ => true) (fun _ _ _ => rfl) (by simpa using short)

theorem lower (g : (X → Bool) → Bool) (ne : mass g ≠ 0)
    (R : Tree X) (ok : ∀ t, R.run t = g t) : Fintype.card X ≤ R.depth := by
  by_contra! short
  exact ne ((congrArg mass (funext ok)).symm.trans (shallow R short))

private def probe (g : (X → Bool) → Bool) :
    List X → (X → Bool) → Tree X
  | [],t => .leaf (g t)
  | x::xs,t => .ask x (fun b => probe g xs (fun y => if y=x then b else t y))

omit [Fintype X] in
private theorem probe_run (g : (X → Bool) → Bool) (xs : List X) (t u : X → Bool)
    (agrees : ∀ x ∉ xs, u x = t x) : (probe g xs u).run t = g t := by
  induction xs generalizing u with
  | nil => exact congrArg g (funext fun x => agrees x (by simp))
  | cons x xs ih =>
    rw [probe,Tree.run]
    apply ih
    intro y off
    by_cases e : y=x
    · simp [e]
    · rw [ite_eq_right e]
      exact agrees y (by simp [e,off])

omit [Fintype X] in
private theorem probe_depth (g : (X → Bool) → Bool) (xs : List X) (u : X → Bool) :
    (probe g xs u).depth = xs.length := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih => simp [probe,Tree.depth,ih]

theorem upper (g : (X → Bool) → Bool) :
    ∃ R : Tree X, (∀ t, R.run t = g t) ∧ R.depth = Fintype.card X := by
  refine ⟨probe g univ.toList (fun _ => false),fun t => probe_run g _ t _ ?_,?_⟩
  · intro x off
    exact (off (mem_toList.mpr (mem_univ x))).elim
  · rw [probe_depth,length_toList,card_univ]

theorem exact_depth (g : (X → Bool) → Bool) (ne : mass g ≠ 0) :
    (∀ R : Tree X, (∀ t, R.run t = g t) → Fintype.card X ≤ R.depth) ∧
      ∃ R : Tree X, (∀ t, R.run t = g t) ∧ R.depth = Fintype.card X :=
  ⟨lower g ne,upper g⟩

end
end BarrierRoundTrip.Raw

#print axioms BarrierRoundTrip.Raw.shallow
#print axioms BarrierRoundTrip.Raw.lower
#print axioms BarrierRoundTrip.Raw.upper
#print axioms BarrierRoundTrip.Raw.exact_depth
