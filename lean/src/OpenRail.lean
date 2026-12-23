import TwistSeal

/-! # Local escape on the lifted ladder

Transported lanes a are parallel in the unfolded coordinates. A physical
lane is a XOR [i>0], so the geometric half-turn stays between columns 0
and 1. It is not moved along with the remote growth cut.
-/
namespace OpenRail
open TwistSeal

abbrev Site := ℤ × Bool
abbrev Mask := ℕ → Bool
abbrev Seed := Bool × Bool
abbrev Star := Bool × Bool × Bool

def physical (i : ℤ) (a : Bool) := a ^^ decide (0 < i)

theorem involution (i : ℤ) (a : Bool) : physical i (physical i a) = a := by
  unfold physical;cases decide (0 < i) <;> cases a <;> rfl

theorem fixed_seam (i : ℤ) (a : Bool) :
    physical (i+1) a = (physical i a ^^ decide (i=0)) := by
  rcases lt_trichotomy i 0 with h|h|h
  · have u : ¬ 0 < i := by omega
    have v : ¬ 0 < i+1 := by omega
    simp [physical,u,v,h.ne]
  · subst i;cases a <;> rfl
  · have v : 0 < i+1 := by omega
    simp [physical,h,v,ne_of_gt h]

theorem straight_cut (n : ℕ) (a : Bool) :
    physical (n+1 : ℕ) a = physical (-((n+1 : ℕ) : ℤ)) (!a) := by
  have h : 0 < ((n+1 : ℕ) : ℤ) := by omega
  have u : ¬ 0 < -((n+1 : ℕ) : ℤ) := by omega
  unfold physical
  rw [decide_eq_true h,decide_eq_false u]; cases a <;> rfl

/-- All four basis assignments are fixed by two bits. -/
def pattern (s : Seed) (k : ℕ) := if k%2 = 0 then s.1 else s.1 ^^ s.2

def stripe (q : Mask) (s : Seed) (i : ℤ) : Bool :=
  if i = 0 then s.2 else
  if i < 0 then pattern s (-i-1).toNat else pattern s i.toNat ^^ q i.toNat

def edge (q : Mask) (s : Seed) (i : ℤ) (a : Bool) :=
  stripe q s i ^^ (decide (0 ≤ i) && a)

def rung (q : Mask) (s : Seed) (i : ℤ) := stripe q s (i-1) ^^ stripe q s i

def star (q : Mask) (s : Seed) (i : ℤ) (a : Bool) : Star :=
  (edge q s (i-1) a, rung q s i, edge q s i a)

def pass (i : ℤ) (a : Bool) (v : Star) := ((v.1 ^^ v.2.2) ^^ v.2.1) = charge i a

theorem global (q : Mask) (s : Seed) (i : ℤ) (a : Bool) :
    law (edge q s) (rung q s) i a := by
  have t : ∀ l r b u v h : Bool, (u ^^ v) = h →
      (((l ^^ (u && b)) ^^ (r ^^ (v && b))) ^^ (l ^^ r)) = (h && b) := by decide
  refine t _ _ _ _ _ _ ?_
  by_cases e : i=0
  · subst i; rfl
  · have eq : decide (0 ≤ i-1) = decide (0 ≤ i) := decide_eq_decide.mpr (by omega)
    rw [eq,decide_eq_false e];cases decide (0 ≤ i) <;> rfl

theorem local_pass (q : Mask) (s : Seed) (i : ℤ) (a : Bool) :
    pass i a (star q s i a) := global q s i a

/-- At each positive radius we can prescribe independently WHICH ONE
of the two closing identifications is retained, for every seed at once. -/
theorem one_closure (q : Mask) (s : Seed) (n : ℕ) (hn : 0<n) (a : Bool) :
    edge q s n a = edge q s (-(n:ℤ)-1) (!a) ↔ a=q n := by
  have neg : -(n:ℤ)-1 < 0 := by omega
  have pos : 0 < (n:ℤ) := by omega
  have idx : (-(-(n:ℤ)-1)-1).toNat = n := by omega
  simp only [edge,stripe,ite_eq_right (ne_of_gt pos),ite_eq_right (not_lt_of_ge pos.le),
    ite_eq_right neg.ne,ite_eq_left neg,idx,Int.toNat_natCast,decide_eq_true pos.le,
    decide_eq_false (not_le_of_gt neg),Bool.false_and,Bool.xor_false,Bool.true_and]
  cases pattern s n <;> cases q n <;> cases a <;> decide

/-- The same edge cannot be the only escape forever if a second
measurement asks for the missing closing identity at that radius. -/
theorem mismatches (q : Mask) (s : Seed) (n : ℕ) (hn : 0<n) :
    edge q s n (!(q n)) ≠ edge q s (-(n:ℤ)-1) (q n) := by
  intro h
  have eq := (one_closure q s n hn (!(q n))).mp (by simpa using h)
  cases e : q n <;> simp [e] at eq
end OpenRail
