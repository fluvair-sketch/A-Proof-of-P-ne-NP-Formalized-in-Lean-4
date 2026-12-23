import PositiveTest

/-! # Dilation of forced parent queries

A block starts with the source bit and ends with `g` zeros. All source
positions use one board. Changing the block width reads only the two words
of the old query, without testing whether any extension is live.
-/

namespace Dilation
open PNP.PrefixLanguage (Word)
open LivePairs LiveFork

def spread (g : ℕ) (s : Word) : Word :=
  s.flatMap (fun b => b :: List.replicate g false)

def mark (g : ℕ) (s p : Word) : Query :=
  (ForcedWord.board (spread g s), spread g p)

@[simp] theorem spread_nil (g : ℕ) : spread g [] = [] := rfl

theorem spread_cons (g : ℕ) (b : Bool) (s : Word) :
    spread g (b :: s) = b :: (List.replicate g false ++ spread g s) := by
  simp only [spread, List.flatMap_cons, List.cons_append]

theorem spread_append (g : ℕ) (s t : Word) :
    spread g (s ++ t) = spread g s ++ spread g t := by
  simp only [spread, List.flatMap_append]

theorem spread_length (g : ℕ) (s : Word) :
    (spread g s).length = s.length * (g + 1) := by
  induction s with
  | nil => simp
  | cons b s ih =>
    rw [spread_cons, List.length_cons, List.length_append, List.length_replicate,
      ih, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem spread_zeros (h n : ℕ) :
    spread h (List.replicate n false) = List.replicate (n * (h + 1)) false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, spread_cons, ih, ← List.replicate_add, ← List.replicate_succ,
      Nat.succ_mul]
    congr 1
    omega

/-- The widths, including the leading bit, multiply under composition. -/
theorem spread_comp (g h : ℕ) (s : Word) :
    spread h (spread g s) = spread ((g + 1) * (h + 1) - 1) s := by
  have width : (g + 1) * (h + 1) - 1 = h + g * (h + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [spread_cons g, spread_cons h, spread_append, spread_zeros, ih, spread_cons,
      ← List.append_assoc, ← List.replicate_add, width]

theorem spread_prefix {p s : Word} (hp : p <+: s) (g : ℕ) :
    spread g p <+: spread g s := by
  obtain ⟨t, rfl⟩ := hp
  rw [spread_append]
  exact List.prefix_append _ _

theorem spread_take {s : Word} {j : ℕ} (hj : j ≤ s.length) (g : ℕ) :
    spread g (s.take j) = (spread g s).take (j * (g + 1)) := by
  have e := List.prefix_iff_eq_take.mp (spread_prefix (List.take_prefix j s) g)
  rw [spread_length, List.length_take, Nat.min_eq_left hj] at e
  exact e

theorem forces {s p : Word} {b : Bool} (h : p ++ [b] <+: s) (g : ℕ) :
    Forced (mark g s p) b := by
  apply ForcedWord.force (spread g s) (spread g p) b
  refine List.IsPrefix.trans ?_ (spread_prefix h g)
  rw [spread_append, spread_cons, spread_nil, List.append_nil]
  exact ⟨List.replicate g false, List.append_assoc (spread g p) [b] _⟩

theorem forces_at {s : Word} {j : ℕ} (hj : j < s.length) (g : ℕ) :
    Forced (mark g s (s.take j)) s[j] := by
  refine forces ?_ g
  rw [← List.take_succ_eq_append_getElem hj]
  exact List.take_prefix _ _

/-- Skip `k` bits, then keep the first bit of every remaining block. -/
private def sample (g : ℕ) : ℕ → Word → Word
  | _, [] => []
  | 0, b :: s => b :: sample g g s
  | k + 1, _ :: s => sample g k s

private theorem sample_skip (g k : ℕ) (s : Word) :
    sample g k (List.replicate k false ++ s) = sample g 0 s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, sample, ih]

def unspread (g : ℕ) (s : Word) : Word := sample g 0 s

theorem unspread_spread (g : ℕ) (s : Word) : unspread g (spread g s) = s := by
  unfold unspread
  induction s with
  | nil => rfl
  | cons b s ih => rw [spread_cons, sample, sample_skip, ih]

theorem spread_inj (g : ℕ) : Function.Injective (spread g) := by
  intro s t e
  simpa only [unspread_spread] using congrArg (unspread g) e

open Complexity.SAT

private def polarity : Clause → Bool
  | [] => false
  | x :: _ => x.sign

private theorem polarities (i : ℕ) (s : Word) :
    (ForcedWord.clauses i s).map polarity = s ++ [true] := by
  induction s generalizing i with
  | nil => rfl
  | cons b s ih =>
    simp only [ForcedWord.clauses, List.map_cons, ForcedWord.pin, polarity, ih,
      List.cons_append]

/-- Read the first literal of each pin and remove the final sentinel.
This is a total parser, not a validity test for boards outside the image. -/
def unboard (z : Word) : Word :=
  (((CNF.decode3? z).getD []).map polarity).dropLast

theorem unboard_board (s : Word) : unboard (ForcedWord.board s) = s := by
  unfold unboard ForcedWord.board
  rw [CNF.decode3?_encode (ForcedWord.clauses_is3CNF 0 s)]
  change ((ForcedWord.clauses 0 s).map polarity).dropLast = s
  rw [polarities, List.dropLast_concat]

def unmark (g : ℕ) (q : Query) : Word × Word :=
  (unspread g (unboard q.1), unspread g q.2)

theorem unmark_mark (g : ℕ) (s p : Word) : unmark g (mark g s p) = (s, p) := by
  simp only [unmark, mark, unboard_board, unspread_spread]

theorem mark_inj (g : ℕ) {s p t r : Word} :
    mark g s p = mark g t r ↔ s = t ∧ p = r := by
  constructor
  · intro e
    have eq := congrArg (unmark g) e
    rw [unmark_mark, unmark_mark] at eq
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Rebuild at any new width, including a narrower one. -/
def recode (g h : ℕ) (q : Query) : Query :=
  let u := unmark g q
  mark h u.1 u.2

theorem recode_mark (g h : ℕ) (s p : Word) :
    recode g h (mark g s p) = mark h s p := by
  simp only [recode, unmark_mark]

theorem step (g h : ℕ) : ∃ E : Query → Query, ∀ s p, E (mark g s p) = mark h s p :=
  ⟨recode g h, recode_mark g h⟩

end Dilation
