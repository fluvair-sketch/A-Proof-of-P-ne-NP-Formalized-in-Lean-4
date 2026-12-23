import MobiusEndpoint

namespace Shutters

inductive Node where
  | start (u : Bool)
  | stop (u : Bool)
  | port (i : ℕ) (a u : Bool)
  | gap (i : ℕ) (a u : Bool)
  deriving DecidableEq

def Good (N : ℕ) : Node → Prop
  | .start _ => True
  | .stop _ => True
  | .port i _ _ => i ≤ N
  | .gap i _ _ => i < N

/-- One step of the matching with color `b`. The terminal port takes
priority over the shutter test, even when `N = 0`. -/
def flip (N : ℕ) (hit : ℕ → Bool) (b : Bool) : Node → Node
  | .start u => .port 0 (!b) u
  | .stop v => .port N b (v ^^ b)
  | .port i a u =>
      if b = a then
        if i = N then .stop (u ^^ a)
        else if hit i then .port i a (!u)
        else .gap i a u
      else if i = 0 then .start u
      else .gap (i - 1) a u
  | .gap i a u =>
      if b = a then
        if hit i then .gap i a (!u)
        else .port i a u
      else .port (i + 1) a u

/-- A coloring for this matching alone. Use the sheet bit on pairs
that toggle it, and distinguish ports from all other nodes elsewhere. -/
def solo (N : ℕ) (hit : ℕ → Bool) (b : Bool) : Node → Bool
  | .start _ => false
  | .stop _ => false
  | .port i a u =>
      if b = a then
        if i = N then true
        else if hit i then u else true
      else true
  | .gap i a u =>
      if b = a then
        if hit i then u else false
      else false

private theorem flip_spec {N} (hit : ℕ → Bool) (b : Bool) {x} (h : Good N x) :
    Good N (flip N hit b x) ∧
    flip N hit b (flip N hit b x) = x ∧
    solo N hit b (flip N hit b x) = (!(solo N hit b x)) := by
  cases x with
  | start u =>
      cases b <;> simp [Good, flip, solo]
  | stop v =>
      cases b <;> cases v <;> simp [Good, flip, solo]
  | port i a u =>
      change i ≤ N at h
      by_cases ha : b = a
      · subst a
        by_cases hi : i = N
        · subst i
          cases b <;> cases u <;> simp [Good, flip, solo]
        · cases ht : hit i with
          | false => simp [Good, flip, solo, hi, ht, Nat.lt_of_le_of_ne h hi]
          | true => simp [Good, flip, solo, hi, ht, h]
      · cases i with
        | zero => cases b <;> cases a <;> simp [Good, flip, solo] at ha ⊢
        | succ i =>
            simp [Good, flip, solo, ha]
            exact h
  | gap i a u =>
      change i < N at h
      by_cases ha : b = a
      · subst a
        cases ht : hit i with
        | false => simp [Good, flip, solo, ht, Nat.ne_of_lt h, Nat.le_of_lt h]
        | true => simp [Good, flip, solo, ht, h]
      · simp [Good, flip, solo, ha]
        exact h

theorem preserves {N} (hit : ℕ → Bool) (b : Bool) {x} (h : Good N x) :
    Good N (flip N hit b x) :=
  (flip_spec hit b h).1

theorem twice {N} (hit : ℕ → Bool) (b : Bool) {x} (h : Good N x) :
    flip N hit b (flip N hit b x) = x :=
  (flip_spec hit b h).2.1

theorem solo_flip {N} (hit : ℕ → Bool) (b : Bool) {x} (h : Good N x) :
    solo N hit b (flip N hit b x) = (!(solo N hit b x)) :=
  (flip_spec hit b h).2.2

theorem free {N} (hit : ℕ → Bool) (b : Bool) {x} (h : Good N x) :
    flip N hit b x ≠ x := by
  intro e
  have hc := solo_flip hit b h
  rw [e] at hc
  have not_self (c : Bool) : c ≠ (!c) := by cases c <;> simp
  exact not_self _ hc

end Shutters
