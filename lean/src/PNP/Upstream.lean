import Std

/-!
# Signed histories, cancellation certificates and the two bills

These are finite, exact results. A history carries its original tag: a repeated
occurrence contributes again. A current need not be a pairwise cancellation.
No bound on the description length of a current follows from its existence.
The matrix-rank, counting-complexity and oracle arguments are separate proofs
in the accompanying note.
-/

namespace PNP.Upstream

variable {H K X : Type}

/-- Sum over an explicit list, including multiplicities. -/
def mass (w : H → Int) : List H → Int
  | [] => 0
  | h :: hs => w h + mass w hs

theorem mass_perm (w : H → Int) {xs ys : List H} (p : xs.Perm ys) :
    mass w xs = mass w ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun z => w x + z) ih
  | swap x y xs => simp only [mass]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `prev` is the predecessor on the current cycles. -/
def residual (w u : H → Int) (prev : H → H) (h : H) : Int :=
  w h - u h + u (prev h)

private theorem mass_residual_raw (w u : H → Int) (prev : H → H) (hs : List H) :
    mass (residual w u prev) hs = mass w hs - mass u hs + mass u (hs.map prev) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.map_cons, mass, residual] at *
    omega

/-- An arbitrary integer current on a permutation preserves the signed sum. -/
theorem mass_residual (w u : H → Int) (prev : H → H) (hs : List H)
    (p : (hs.map prev).Perm hs) : mass (residual w u prev) hs = mass w hs := by
  rw [mass_residual_raw, mass_perm u p]
  omega

theorem zero_of_current (w u : H → Int) (prev : H → H) (hs : List H)
    (p : (hs.map prev).Perm hs) (localEq : ∀ h ∈ hs, residual w u prev h = 0) :
    mass w hs = 0 := by
  rw [← mass_residual w u prev hs p]
  clear p
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    have head := localEq h (by simp)
    have tail := ih (fun a ha => localEq a (List.mem_cons.mpr (.inr ha)))
    simp [mass, head, tail]

/-- A sign-reversing permutation is the special case of positive-part current. -/
theorem zero_of_opposite (w : H → Int) (prev : H → H) (hs : List H)
    (p : (hs.map prev).Perm hs) (opp : ∀ h ∈ hs, w (prev h) = -w h) :
    mass w hs = 0 := by
  apply zero_of_current w (fun h => if 0 ≤ w h then w h else 0) prev hs p
  intro h hh
  simp only [residual, opp h hh]
  split <;> split <;> omega

/-- Prefix sums on the first `n` tags, numbered from zero. -/
def part (w : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => part w n + w n

/-- The incoming and outgoing current at tag `i` use edges `i` and `i+1`. -/
def line (w f : Nat → Int) (i : Nat) : Int := w i - f (i+1) + f i

theorem line_sum (w f : Nat → Int) (n : Nat) :
    part (line w f) n = part w n - f n + f 0 := by
  induction n with
  | zero => simp only [part]; omega
  | succ n ih => simp only [part, line] at *; omega

private theorem part_zero (w : Nat → Int) (n : Nat) (hz : ∀ i, i < n → w i = 0) :
    part w n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := ih (fun i hi => hz i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have b := hz n (Nat.lt_succ_self n)
    simp [part, a, b]

/-- Unrestricted currents are complete for zero sums; this gives no short circuit. -/
theorem zero_iff_line (w : Nat → Int) (n : Nat) :
    part w n = 0 ↔ ∃ f : Nat → Int, f 0 = 0 ∧ f n = 0 ∧ ∀ i, i < n → line w f i = 0 := by
  constructor
  · intro h
    refine ⟨part w, rfl, h, ?_⟩
    intro i _
    simp only [line, part]
    omega
  · rintro ⟨f, h₀, hn, hz⟩
    have z := part_zero (line w f) n hz
    have e := line_sum w f n
    omega

/-- One diagonal cell, before and after an independently chosen current. -/
structure Cell (H : Type) where
  tags : List H
  w : H → Int
  u : H → Int
  prev : H → H
  perm : (tags.map prev).Perm tags

def Cell.value (a : Cell H) : Int := mass a.w a.tags

/-- This charges a surviving tag, not just a nonzero final signed sum. -/
def hasTag (w : H → Int) : List H → Bool
  | [] => false
  | h :: hs => if w h = 0 then hasTag w hs else true

def Cell.pays (a : Cell H) : Bool := hasTag (residual a.w a.u a.prev) a.tags

private theorem clear_zero (w : H → Int) (hs : List H) :
    hasTag w hs = false → mass w hs = 0 := by
  induction hs with
  | nil => intro _; rfl
  | cons h hs ih =>
    by_cases hw : w h = 0
    · intro e
      have tail := ih (by simpa [hasTag, hw] using e)
      simp [mass, hw, tail]
    · simp [hasTag, hw]

theorem Cell.zero_of_free (a : Cell H) (e : a.pays = false) : a.value = 0 := by
  unfold Cell.value
  rw [← mass_residual a.w a.u a.prev a.tags a.perm]
  exact clear_zero _ _ e

/-- The controller and the replacement are shared, not optimized independently. -/
theorem diagonal_balance (z replacement f : Int) (self : z = 1 + f) :
    (z - replacement) + (replacement - f) = 1 := by omega

theorem one_pays (a : Cell H) (b : Cell K) (e : a.value + b.value = 1) :
    a.pays = true ∨ b.pays = true := by
  cases ha : a.pays with
  | true => exact Or.inl rfl
  | false =>
    cases hb : b.pays with
    | true => exact Or.inr rfl
    | false =>
      have h := a.zero_of_free ha
      have k := b.zero_of_free hb
      omega

def bitCost (p : Bool) : Nat := if p then 1 else 0

def charges (p : X → Bool) : List X → Nat
  | [] => 0
  | x :: xs => bitCost (p x) + charges p xs

private theorem two_bits (p q : Bool) (h : p = true ∨ q = true) :
    bitCost p + bitCost q = 1 + bitCost (p && q) := by
  cases p <;> cases q <;> simp_all [bitCost]

/-- Exact surplus of the two residual-tag tests on the diagonal. These tests
    are lower bounds on per-bill exceptional-row counts, not on general rank. -/
theorem diagonal_charges (a : X → Cell H) (b : X → Cell K) (xs : List X)
    (diag : ∀ x ∈ xs, (a x).value + (b x).value = 1) :
    charges (fun x => (a x).pays) xs + charges (fun x => (b x).pays) xs =
      xs.length + charges (fun x => (a x).pays && (b x).pays) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := two_bits _ _ (one_pays (a x) (b x) (diag x (by simp)))
    have t := ih (fun y hy => diag y (List.mem_cons.mpr (.inr hy)))
    simp only [charges, List.length_cons]
    omega

/-- Unit charge of an integer multiple of an identity, per coordinate. -/
def active (v : Int) : Nat := if v = 0 then 0 else 1

/-- With `t` assignments, `a` accepting, and replacement threshold `k`,
    the original RUN contributes `1+2t`, and the new RUN `2(a+t-k)`.
    Both BASE instructions contribute one. -/
theorem count_units (t a k : Int) :
    active ((1 + (1 + 2*t)) - (1 + 2*(a + (t-k)))) +
    active ((1 + 2*(a + (t-k))) - (1 + 2*t)) = if k = a then 1 else 2 := by
  have hc : (1 + (1 + 2*t)) - (1 + 2*(a + (t-k))) ≠ 0 := by omega
  unfold active
  by_cases e : k = a
  · have hd : (1 + 2*(a + (t-k))) - (1 + 2*t) = 0 := by omega
    rw [if_neg hc, if_pos hd, if_pos e]
  · have hd : (1 + 2*(a + (t-k))) - (1 + 2*t) ≠ 0 := by omega
    rw [if_neg hc, if_neg hd, if_neg e]

/-- Any choice strictly below twice the attainable baseline gives the exact count. -/
theorem below_double_iff (N : Nat) (nonempty : 0 < N) (t a k : Int) :
    N * (active ((1 + (1 + 2*t)) - (1 + 2*(a + (t-k)))) +
         active ((1 + 2*(a + (t-k))) - (1 + 2*t))) < N + N ↔ k = a := by
  rw [count_units]
  by_cases e : k = a
  · rw [if_pos e, Nat.mul_one]
    omega
  · rw [if_neg e, show (2 : Nat) = 1 + 1 from rfl, Nat.mul_add, Nat.mul_one]
    omega

end PNP.Upstream
