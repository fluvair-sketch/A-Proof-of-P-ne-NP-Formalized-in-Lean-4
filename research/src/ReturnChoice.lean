import RingPlay

/-! # Respond to a question after publishing each longer ring

The enlarged window at stage n is [-n,n], n ≥ 1. An old comparison of
endpoint slots, once measured, can remain valid on BOTH ends forever.
Nothing is promised about the unmeasured second identification.
-/
namespace ReturnChoice
open TwistSeal OpenRail RingPlay

abbrev Script := ℕ → Site

def allowed (u : Script) := ∀ n, 0<n → inside n (u n).1

/-- If the question touches the return, select that physical edge. -/
def choose (u : Script) : Mask := fun n =>
  if (u n).1 = n then (u n).2 else if (u n).1 = -(n:ℤ) then !(u n).2 else false

def reply (u : Script) (s : Seed) (m : ℕ) :=
  star (choose u) s (u m).1 (u m).2

theorem all_past (u : Script) (h : allowed u) (s : Seed) (b : Bool) {m n : ℕ}
    (hm : 0<m) (le : m ≤ n) :
    logLine (choose u) s n b (u m).1 (u m).2 = reply u s m := by
  have l := (h m hm).1
  have r := (h m hm).2
  apply line _ _ (by omega) _ _ _ ⟨by omega,by omega⟩
  · intro e
    have same : n=m := by omega
    subst n
    right
    unfold choose
    rw [ite_eq_left e]
  · intro e
    have same : n=m := by omega
    subst n
    right
    unfold choose
    rw [ite_eq_right (by omega),ite_eq_left e]

theorem before {q p : Mask} {n : ℕ} (equal : ∀ j ≤ n, q j = p j) (s : Seed)
    (i : ℤ) (hi : i ≤ (n:ℤ)) : stripe q s i = stripe p s i := by
  unfold stripe
  rw [equal i.toNat (by omega)]

theorem causal {u v : Script} {n : ℕ} (same : ∀ j ≤ n, u j = v j)
    (s : Seed) (b : Bool) (i : ℤ) (hi : inside n i) (a : Bool) :
    logLine (choose u) s n b i a = logLine (choose v) s n b i a := by
  have ch (j) (hj : j ≤ n) : choose u j = choose v j := by unfold choose;rw [same j hj]
  have valid (k : ℤ) (hk : k ≤ (n:ℤ)) : edge (choose u) s k = edge (choose v) s k := by
    funext z;unfold edge;rw [before ch s k hk]
  have w (k : ℤ) (hk : k ≤ (n:ℤ)) : wire (choose u) s n b k = wire (choose v) s n b k := by
    funext z;unfold wire seam
    rw [valid n le_rfl,valid (-(n:ℤ)-1) (by omega),valid k hk]
  have le := hi.2
  rw [logLine,logLine,w i le,w (i-1) (by omega),rung,rung,before ch s i le,
    before ch s (i-1) (by omega)]

/-- If a return was selected at radius m, the bit values at both of its
old endpoints, not only the value on the questioned side, agree at every
future stage. At a later cut these are slots of different physical edges. -/
theorem preserves_pair (q : Mask) (s : Seed) (b : Bool) {m n : ℕ}
    (hm : 0<m) (le : m ≤ n) :
    wire q s n b m (q m) = edge q s m (q m) ∧
    wire q s n b (-(m:ℤ)-1) (!(q m)) = edge q s m (q m) := by
  have eq := (one_closure q s m hm (q m)).mpr rfl
  by_cases e : m=n
  · subst n
    have r : wire q s m b m (q m) = edge q s m (q m) := by
      unfold wire;rw [ite_eq_left rfl];exact (kept q s hm _ _ rfl).1
    exact ⟨r,(closed _ _ _ _ _).symm.trans r⟩
  · unfold wire
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨rfl,eq.symm⟩

/-- Both legal sheets converge to the same full local star at every
fixed site, whether or not that site has ever been asked. -/
theorem stabilizes (q : Mask) (s : Seed) (i : ℤ) (a b : Bool) :
    ∀ n : ℕ, i.natAbs < n → logLine q s n b i a = star q s i a := by
  intro n large
  exact line q s (by omega) _ _ _ ⟨by omega,by omega⟩ (by omega) (by omega)
end ReturnChoice
