import PositiveTest

/-! # Clock arithmetic for forced words

The board contributes a quadratic term and a fixed offset. Removing the
fixed offset makes dilation of the prefix act by ordinary multiplication.
-/

namespace GearArithmetic
open PNP.PrefixLanguage (Word)
open Complexity.SAT
open ForcedWord (clauses pin)

def base (n p : ℕ) := 6*n*n + 34*n + 32 + p

private theorem pin_length (i : ℕ) (b : Bool) :
    ((pin i b).encode ++ [true, false]).length = 6*i + 14 := by
  simp only [List.length_append, Clause.length_encode, pin, List.foldr_cons,
    List.foldr_nil, Lit.encodeRaw_length, List.length_cons, List.length_nil]
  omega

private theorem clauses_length (i : ℕ) (s : Word) :
    (CNF.encode (clauses i s)).length =
      6*i*(s.length + 1) + 3*s.length*s.length + 17*s.length + 14 := by
  induction s generalizing i with
  | nil =>
    rw [clauses, CNF.encode_cons, CNF.encode_nil, List.append_nil, pin_length,
      List.length_nil]
    ring
  | cons b s ih =>
    rw [clauses, CNF.encode_cons, List.length_append, pin_length, ih, List.length_cons]
    ring

theorem board_length (s : Word) :
    (ForcedWord.board s).length = 3*s.length*s.length + 17*s.length + 14 := by
  rw [ForcedWord.board, clauses_length]
  ring

theorem clock (s p : Word) :
    (Complexity.pair (ForcedWord.board s) p).length + 2 = base s.length p.length := by
  rw [Complexity.pair_length, board_length, base]
  ring

/-- Shift by minus 32 without truncating any positive-modulus residue. -/
def centered (m t : ℕ) := (t + 32*m - 32) % m

theorem centered_mod (m t : ℕ) (hm : 0 < m) : centered m (t % m) = centered m t := by
  have h : 32 ≤ 32*m := by omega
  unfold centered
  rw [Nat.add_sub_assoc h, Nat.mod_add_mod, ← Nat.add_sub_assoc h]

theorem reduce (m n p : ℕ) (hm : 0 < m) (div : m ∣ n) :
    centered m (base n p) = p % m := by
  have raw : base n p % m = (p + 32) % m := by
    obtain ⟨k, rfl⟩ := div
    have e : base (m*k) p = p + 32 + m * (6*k*(m*k) + 34*k) := by
      unfold base
      ring
    rw [e, Nat.add_mul_mod_self_left]
  rw [← centered_mod m (base n p) hm, raw, centered_mod m (p + 32) hm, centered,
    show p + 32 + 32*m - 32 = p + 32*m by omega, Nat.add_mul_mod_self_right]

theorem scale (m c p : ℕ) : (p*c) % (m*c) = (p%m)*c := by
  rw [Nat.mul_comm p c, Nat.mul_comm m c, Nat.mul_mod_mul_left, Nat.mul_comm c (p%m)]

/-- Adding back the offset recovers the original residue. -/
theorem restore (m t : ℕ) (hm : 0 < m) : (centered m t + 32) % m = t % m := by
  have h : 32 ≤ t + 32*m := by omega
  rw [centered, Nat.mod_add_mod, Nat.sub_add_cancel h, Nat.add_mul_mod_self_right]

theorem centered_eq_iff (m u v : ℕ) (hm : 0 < m) :
    centered m u = centered m v ↔ u % m = v % m := by
  constructor
  · intro h
    rw [← restore m u hm, ← restore m v hm, h]
  · intro h
    rw [← centered_mod m u hm, ← centered_mod m v hm, h]

theorem centered_scale (m c n p : ℕ) (hm : 0 < m) (hc : 0 < c) (div : m ∣ n) :
    centered (c*m) (base (n*c) (p*c)) = centered m (base n p) * c := by
  have d : c*m ∣ n*c := by
    obtain ⟨k, rfl⟩ := div
    exact ⟨k, by ring⟩
  rw [reduce (c*m) (n*c) (p*c) (Nat.mul_pos hc hm) d, reduce m n p hm div,
    Nat.mul_comm c m, scale]

def «convert» (m c v : ℕ) := (c*v + 32 + 32*c*m - 32*c) % (c*m)

private theorem convert_eq (m c v : ℕ) (hm : 0 < m) :
    «convert» m c v = (centered m v * c + 32) % (c*m) := by
  have h : 32 ≤ v + 32*m := by omega
  have e : c*v + 32 + 32*c*m = (v + 32*m - 32)*c + 32 + 32*c := by
    calc
      _ = (v + 32*m)*c + 32 := by ring
      _ = (v + 32*m - 32 + 32)*c + 32 := by rw [Nat.sub_add_cancel h]
      _ = _ := by ring
  rw [«convert», e, Nat.add_sub_cancel, centered, Nat.mul_comm c m,
    ← scale, Nat.mod_add_mod]

theorem transfer (m c n p : ℕ) (hm : 0 < m) (hc : 0 < c) (div : m ∣ n) :
    base (n*c) (p*c) % (c*m) = «convert» m c (base n p % m) := by
  rw [convert_eq m c _ hm, centered_mod m _ hm,
    ← restore (c*m) (base (n*c) (p*c)) (Nat.mul_pos hc hm),
    centered_scale m c n p hm hc div]

theorem reflects (m c n p q : ℕ) (hm : 0 < m) (hc : 0 < c) (div : m ∣ n) :
    base n p % m = base n q % m ↔
      base (n*c) (p*c) % (c*m) = base (n*c) (q*c) % (c*m) := by
  rw [← centered_eq_iff m _ _ hm, ← centered_eq_iff (c*m) _ _ (Nat.mul_pos hc hm),
    centered_scale m c n p hm hc div, centered_scale m c n q hm hc div]
  exact ⟨fun h => congrArg (· * c) h, fun h => Nat.mul_right_cancel hc h⟩

end GearArithmetic
