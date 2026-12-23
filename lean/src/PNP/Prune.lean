import Std

/-!
# Recovering an assignment by pruning a prefix pool

This is the pruning argument of Chapter 4, lines 93–115. Fix the formula in the
Boolean verifier `sat` and in the batch rule `mark`. Here `n` is the required
assignment length, not the size of the formula encoding. The algorithm never
queries `Live`. Only the proof uses that predicate, existentially over the pool.

The bounds below count stored prefixes and bound the number of batch reductions
per layer. They do not bound the cost of computing the marks. This is not a
clocked Lean Complexitylib implementation or a polynomial-time SAT theorem.
-/

namespace PNP.Prune

abbrev Word := List Bool
abbrev Pool := List Word

/-- A fixed rule can recompute its marks from the entire current batch. -/
abbrev Mark := Pool → Word → Bool

/-- Distinct prefixes all at the same depth. -/
def AtDepth (d : Nat) (xs : Pool) : Prop :=
  xs.Nodup ∧ ∀ p ∈ xs, p.length = d

/-- A live prefix has an actual satisfying continuation to length `n`. -/
def Live (n : Nat) (sat : Word → Bool) (p : Word) : Prop :=
  ∃ x : Word, List.IsPrefix p x ∧ x.length = n ∧ sat x = true

def HasLive (n : Nat) (sat : Word → Bool) (xs : Pool) : Prop :=
  ∃ p ∈ xs, Live n sat p

/-- Extend on the right in a fixed order, without testing satisfiability. -/
def expand (xs : Pool) : Pool :=
  xs.flatMap fun p => [p ++ [false], p ++ [true]]

/-- The actual retained list. The cap is redundant for lists of size `B < m`;
it enforces strict shrinkage even on batches where the rule has no guarantee. -/
def retain (m : Nat) (mark : Mark) (batch : Pool) : Pool :=
  (batch.filter (mark batch)).take (m - 1)

/-- Only a live, well-formed, full batch must be hit. No requirement is made
about a particular live prefix, its extension, or the other members retained. -/
def Hits (n m : Nat) (sat : Word → Bool) (mark : Mark) : Prop :=
  ∀ d ≤ n, ∀ batch : Pool, AtDepth d batch → batch.length = m →
    HasLive n sat batch → HasLive n sat (retain m mark batch)

/-- Replace the first `m` candidates; the tail is not submitted to the rule. -/
def cut (m : Nat) (mark : Mark) (xs : Pool) : Pool :=
  retain m mark (xs.take m) ++ xs.drop m

def pruneLoop (m : Nat) (mark : Mark) : Nat → Pool → Pool
  | 0, xs => xs
  | fuel + 1, xs =>
    if m ≤ xs.length then pruneLoop m mark fuel (cut m mark xs) else xs

/-- Each full batch saves at least one place. Stop as soon as no full batch fits. -/
def prune (m : Nat) (mark : Mark) (xs : Pool) : Pool :=
  pruneLoop m mark (xs.length + 1 - m) xs

/-- The root is the singleton pool containing the empty prefix. -/
def layer (m : Nat) (mark : Mark) : Nat → Pool
  | 0 => [[]]
  | d + 1 => prune m mark (expand (layer m mark d))

/-- Direct verification of the final candidates. -/
def checkLeaves (n m : Nat) (sat : Word → Bool) (mark : Mark) : Bool :=
  (layer m mark n).any sat

variable {n m d : Nat} {sat : Word → Bool} {mark : Mark} {xs ys : Pool}

/-- For the usual small lists it suffices to hit before applying the cap.
Even the size premise here is needed only on live batches. -/
theorem hits_of_short_lists
    (h : ∀ d ≤ n, ∀ batch : Pool, AtDepth d batch → batch.length = m →
      HasLive n sat batch → (batch.filter (mark batch)).length < m ∧
        HasLive n sat (batch.filter (mark batch))) : Hits n m sat mark := by
  intro d hd batch hb hlen hl
  obtain ⟨hsmall, hhit⟩ := h d hd batch hb hlen hl
  have he : retain m mark batch = batch.filter (mark batch) := by
    unfold retain
    apply List.take_of_length_le
    omega
  rw [he]
  exact hhit

/-! ## Binary expansion -/

theorem AtDepth.sublist (hx : AtDepth d xs) (h : ys.Sublist xs) : AtDepth d ys :=
  ⟨hx.1.sublist h, fun p hp => hx.2 p (h.subset hp)⟩

theorem mem_expand {q : Word} :
    q ∈ expand xs ↔ ∃ p ∈ xs, ∃ b : Bool, q = p ++ [b] := by
  unfold expand
  constructor
  · intro h
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp h
    refine ⟨p, hp, ?_⟩
    rcases List.mem_cons.mp hq with he | he
    · exact ⟨false, he⟩
    · exact ⟨true, List.mem_singleton.mp he⟩
  · rintro ⟨p, hp, b, rfl⟩
    exact List.mem_flatMap.mpr ⟨p, hp, by cases b <;> simp⟩

theorem expand_cons (p : Word) (xs : Pool) :
    expand (p :: xs) = (p ++ [false]) :: (p ++ [true]) :: expand xs := by
  simp [expand]

theorem length_expand (xs : Pool) : (expand xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp [expand_cons, ih, Nat.mul_add, Nat.add_assoc]

theorem nodup_expand (hx : xs.Nodup) : (expand xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons p xs ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hx
    have fresh (b : Bool) : p ++ [b] ∉ expand xs := by
      intro h
      obtain ⟨q, hq, c, he⟩ := mem_expand.mp h
      have hpq : p = q := List.append_inj_left' he rfl
      exact hnot (hpq.symm ▸ hq)
    rw [expand_cons]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fresh true, ih htail⟩⟩
    intro h
    rcases List.mem_cons.mp h with he | he
    · have hbad : [false] = [true] := List.append_inj_right' he rfl
      cases hbad
    · exact fresh false he

theorem atDepth_expand (hx : AtDepth d xs) : AtDepth (d + 1) (expand xs) := by
  refine ⟨nodup_expand hx.1, ?_⟩
  intro q hq
  obtain ⟨p, hp, b, rfl⟩ := mem_expand.mp hq
  simp [hx.2 p hp]

theorem hasLive_expand (hx : AtDepth d xs) (hd : d < n) (hl : HasLive n sat xs) :
    HasLive n sat (expand xs) := by
  obtain ⟨p, hp, x, ⟨s, rfl⟩, hlen, hs⟩ := hl
  cases s with
  | nil =>
    rw [List.append_nil, hx.2 p hp] at hlen
    omega
  | cons b rest =>
    refine ⟨p ++ [b], mem_expand.mpr ⟨p, hp, b, rfl⟩, p ++ (b :: rest), ?_, hlen, hs⟩
    exact ⟨rest, by simp [List.append_assoc]⟩

/-! ## One full batch and repeated pruning -/

theorem retain_sublist (m : Nat) (mark : Mark) (batch : Pool) :
    (retain m mark batch).Sublist batch := by
  unfold retain
  exact (List.take_sublist _ _).trans List.filter_sublist

theorem cut_sublist (m : Nat) (mark : Mark) (xs : Pool) :
    (cut m mark xs).Sublist xs := by
  have h := (retain_sublist m mark (xs.take m)).append (List.Sublist.refl (xs.drop m))
  rw [List.take_append_drop] at h
  exact h

theorem length_cut_lt (hm : 0 < m) (mark : Mark) (hfull : m ≤ xs.length) :
    (cut m mark xs).length < xs.length := by
  unfold cut retain
  rw [List.length_append, List.length_drop]
  have h := List.length_take_le (m - 1) ((xs.take m).filter (mark (xs.take m)))
  omega

/-- Inside the batch we get a possibly different `q`. Outside it the original
`p` remains, even if the retained sublist of the batch is empty. -/
theorem hasLive_cut (hit : Hits n m sat mark) (hd : d ≤ n) (hx : AtDepth d xs)
    (hfull : m ≤ xs.length) (hl : HasLive n sat xs) : HasLive n sat (cut m mark xs) := by
  obtain ⟨p, hp, hlive⟩ := hl
  rw [← List.take_append_drop m xs, List.mem_append] at hp
  unfold cut
  rcases hp with hin | hout
  · have hb : AtDepth d (xs.take m) := hx.sublist (List.take_sublist _ _)
    obtain ⟨q, hq, hqLive⟩ := hit d hd (xs.take m) hb (List.length_take_of_le hfull)
      ⟨p, hin, hlive⟩
    exact ⟨q, List.mem_append.mpr (.inl hq), hqLive⟩
  · exact ⟨p, List.mem_append.mpr (.inr hout), hlive⟩

theorem pruneLoop_sublist (m : Nat) (mark : Mark) (fuel : Nat) (xs : Pool) :
    (pruneLoop m mark fuel xs).Sublist xs := by
  induction fuel generalizing xs with
  | zero => exact List.Sublist.refl _
  | succ fuel ih =>
    rw [pruneLoop]
    split
    · exact (ih _).trans (cut_sublist m mark xs)
    · exact List.Sublist.refl _

theorem length_prune_lt (hm : 0 < m) (mark : Mark) (xs : Pool) :
    (prune m mark xs).length < m := by
  have bound (fuel : Nat) (ys : Pool) (h : ys.length + 1 ≤ m + fuel) :
      (pruneLoop m mark fuel ys).length < m := by
    induction fuel generalizing ys with
    | zero => rw [pruneLoop]; omega
    | succ fuel ih =>
      rw [pruneLoop]
      split
      next hfull =>
        have hs := length_cut_lt hm mark hfull
        apply ih
        omega
      next hshort => omega
  unfold prune
  apply bound
  omega

theorem hasLive_prune (hit : Hits n m sat mark) (hd : d ≤ n) (hx : AtDepth d xs)
    (hl : HasLive n sat xs) : HasLive n sat (prune m mark xs) := by
  have step (fuel : Nat) (ys : Pool) (hy : AtDepth d ys) (h : HasLive n sat ys) :
      HasLive n sat (pruneLoop m mark fuel ys) := by
    induction fuel generalizing ys with
    | zero => exact h
    | succ fuel ih =>
      rw [pruneLoop]
      split
      next hfull =>
        exact ih _ (hy.sublist (cut_sublist m mark ys)) (hasLive_cut hit hd hy hfull h)
      next => exact h
  exact step _ _ hx hl

/-! ## The run from the empty prefix to the leaves -/

theorem layer_atDepth (m : Nat) (mark : Mark) (d : Nat) : AtDepth d (layer m mark d) := by
  induction d with
  | zero => simp [AtDepth, layer]
  | succ d ih =>
    rw [layer, prune]
    exact (atDepth_expand ih).sublist (pruneLoop_sublist _ _ _ _)

/-- `1 < m` covers the initial singleton as well as all pruned layers. -/
theorem layer_length_lt (hm : 1 < m) (mark : Mark) (d : Nat) :
    (layer m mark d).length < m := by
  cases d with
  | zero => exact hm
  | succ d =>
    rw [layer]
    exact length_prune_lt (by omega) mark _

/-- Temporary pool size and the actual fuel supplied to the next pruning loop. -/
theorem expansion_bounds (hm : 1 < m) (mark : Mark) (d : Nat) :
    (expand (layer m mark d)).length ≤ 2 * (m - 1) ∧
    (expand (layer m mark d)).length + 1 - m ≤ m - 1 := by
  have h := layer_length_lt hm mark d
  rw [length_expand]
  constructor <;> omega

theorem layer_hasLive (hit : Hits n m sat mark)
    (sol : ∃ x : Word, x.length = n ∧ sat x = true) (d : Nat) (hd : d ≤ n) :
    HasLive n sat (layer m mark d) := by
  induction d with
  | zero =>
    obtain ⟨x, hlen, hs⟩ := sol
    exact ⟨[], by simp [layer], x, ⟨x, rfl⟩, hlen, hs⟩
  | succ d ih =>
    have hdepth := layer_atDepth m mark d
    rw [layer]
    exact hasLive_prune hit hd (atDepth_expand hdepth)
      (hasLive_expand hdepth hd (ih (by omega)))

/-- At depth `n` a satisfying continuation must have empty suffix. The assignment
found here need not be the one used to establish the premise `sol`. -/
theorem solution_at_leaf (hit : Hits n m sat mark)
    (sol : ∃ x : Word, x.length = n ∧ sat x = true) :
    ∃ p ∈ layer m mark n, p.length = n ∧ sat p = true := by
  obtain ⟨p, hp, x, ⟨s, rfl⟩, hlen, hs⟩ := layer_hasLive hit sol n (Nat.le_refl n)
  have hpLen := (layer_atDepth m mark n).2 p hp
  rw [List.length_append] at hlen
  have hempty : s = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨p, hp, hpLen, by simpa [hempty] using hs⟩

theorem checkLeaves_iff (hit : Hits n m sat mark) :
    checkLeaves n m sat mark = true ↔ ∃ x : Word, x.length = n ∧ sat x = true := by
  rw [checkLeaves, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hs⟩
    exact ⟨x, (layer_atDepth m mark n).2 x hx, hs⟩
  · intro sol
    obtain ⟨p, hp, _, hs⟩ := solution_at_leaf hit sol
    exact ⟨p, hp, hs⟩

end PNP.Prune
