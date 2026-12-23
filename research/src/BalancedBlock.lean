import PageEndpoint

namespace BalancedBlock

abbrev Word := List Bool

def tile (b : Bool) : Word :=
  if b then [false, true, false, false] else [false, false, true, false]

def pack (w : Word) : Word := w.flatMap tile

private theorem pack_cons (b : Bool) (w : Word) :
    pack (b :: w) = tile b ++ pack w := by
  simp only [pack, List.flatMap_cons]

theorem length (w : Word) : (pack w).length = 4 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have ht : (tile b).length = 4 := by cases b <;> rfl
    rw [pack_cons, List.length_append, ht, ih]
    exact (Nat.add_comm 4 (4 * w.length)).trans (Nat.mul_succ 4 w.length).symm

theorem weight (w : Word) : (pack w).count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have ht : (tile b).count true = 1 := by cases b <;> rfl
    rw [pack_cons, List.count_append, ht, ih]
    exact Nat.add_comm 1 w.length

theorem injective : Function.Injective pack := by
  intro x y h
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons c y => cases c <;> simp [pack, tile] at h
  | cons b x ih =>
    cases y with
    | nil => cases b <;> simp [pack, tile] at h
    | cons c y =>
      have hc : b = c ∧ pack x = pack y := by
        cases b <;> cases c <;> simp [pack_cons, tile] at h ⊢ <;> exact h
      rw [hc.1]
      apply congrArg (List.cons c)
      apply ih
      exact hc.2

def pairs (s : Word) (a b : Bool) : ℕ := (s.zip s.tail).count (a, b)

-- Cutting at a shared bit partitions the adjacent pairs without losing an edge.
private theorem pairs_split (l : Word) (c : Bool) (s : Word) (a b : Bool) :
    pairs (l ++ (c :: s)) a b = pairs (l ++ [c]) a b + pairs (c :: s) a b := by
  have hz : (l ++ (c :: s)).zip (l ++ (c :: s)).tail =
      (l ++ [c]).zip (l ++ [c]).tail ++ (c :: s).zip (c :: s).tail := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      cases l with
      | nil => rfl
      | cons v l => exact congrArg (List.cons (u, v)) ih
  unfold pairs
  rw [hz, List.count_append]

-- Both tiles have the same endpoints and the same three internal pairs.
private theorem pairs_tile (l r : Word) (d a b : Bool) :
    pairs (l ++ (tile d ++ r)) a b =
      pairs (l ++ [false]) a b + (pairs (tile false) a b + pairs (false :: r) a b) := by
  have splitTile (u v : Bool) :
      pairs (l ++ (false :: u :: v :: false :: r)) a b =
        pairs (l ++ [false]) a b + (pairs [false, u, v, false] a b + pairs (false :: r) a b) := by
    rw [pairs_split]
    exact congrArg (Nat.add (pairs (l ++ [false]) a b))
      (pairs_split [false, u, v] false r a b)
  have hd : pairs (tile d) a b = pairs (tile false) a b := by
    cases d <;> cases a <;> cases b <;> rfl
  rw [← hd]
  cases d with
  | false => exact splitTile false true
  | true => exact splitTile true false

theorem equal_pairs (x y l r : Word) (h : x.length = y.length) (a b : Bool) :
    pairs (l ++ pack x ++ r) a b = pairs (l ++ pack y ++ r) a b := by
  induction x generalizing y l with
  | nil =>
    cases y with
    | nil => rfl
    | cons d y => simp at h
  | cons d x ih =>
    cases y with
    | nil => simp at h
    | cons e y =>
      have rest : pairs (false :: (pack x ++ r)) a b = pairs (false :: (pack y ++ r)) a b :=
        ih y [false] (Nat.succ.inj h)
      simp only [pack_cons, List.append_assoc, pairs_tile, rest]

end BalancedBlock
