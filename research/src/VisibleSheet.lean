import TwoLaps

/-! # A local price for closing on the second lap

On the two-lap cover the lifted sheets are not the same as the two
finite histories satisfying only their own half of the checks. The latter
can differ on a single remote edge. The former must differ on one rail
of EVERY cut, including a fixed cut near the origin.
-/
namespace VisibleSheet
open TwistSeal Memory TwoLaps

def state (X : Table) (i : ℤ) := flux (X.rails i)

theorem step (X : Table) (i : ℤ) : state X i = (state X (i-1) ^^ decide (i=0)) :=
  flux_step (X.meets i)

theorem origin (X : Table) (n : ℕ) : state X n = state X 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step,decide_eq_false (by omega),Bool.xor_false,
      show ((n+1:ℕ):ℤ)-1 = n by omega,ih]

theorem left (X : Table) (n : ℕ) : state X (-(n:ℤ)-1) = !state X 0 := by
  have h := jump (n:=n) (fun i _ _ => X.meets i)
  change state X n ≠ state X (-(n:ℤ)-1) at h
  rw [origin] at h
  exact (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ h

/-- It suffices to keep one genuine two-sheet closure, however far away.
The two history bits at the central cut are then necessarily opposite. -/
theorem witness {D : Bool → Table} {n : ℕ} (h : zips D n) :
    state (D false) 0 ≠ state (D true) 0 := by
  have e : state (D false) n = state (D true) (-(n:ℤ)-1) := by
    unfold state
    rw [← flux_swap ((D true).rails _)]
    exact congrArg flux (funext (h false))
  rw [origin,left] at e
  rw [e]
  cases state (D true) 0 <;> decide

theorem every_cut {D : Bool → Table} {n : ℕ} (h : zips D n) (i : ℤ) :
    state (D false) i ≠ state (D true) i := by
  have ne := witness h
  by_cases pos : 0 ≤ i
  · have e : i = (i.toNat : ℤ) := (Int.toNat_of_nonneg pos).symm
    rw [e,origin,origin];exact ne
  · have e : i = -(((-i-1).toNat:ℕ):ℤ)-1 := by omega
    rw [e,left,left]
    exact (by decide : ∀ a b : Bool, a ≠ b → (!a) ≠ (!b)) _ _ ne

theorem rail_difference {D : Bool → Table} {n : ℕ} (h : zips D n) (i : ℤ) :
    ∃! a : Bool, (D false).rails i a ≠ (D true).rails i a := by
  have ne := every_cut h i
  have f : ∀ a b c d : Bool, (a ^^ b) ≠ (c ^^ d) →
      (a ≠ c ∧ b = d) ∨ (a = c ∧ b ≠ d) := by decide
  rcases f ((D false).rails i false) ((D false).rails i true) ((D true).rails i false)
      ((D true).rails i true) ne with ⟨l,r⟩|⟨l,r⟩
  · refine ⟨false,l,?_⟩
    intro a bad;cases a;exact rfl;exact (bad r).elim
  · refine ⟨true,r,?_⟩
    intro a bad;cases a;exact (bad l).elim;exact rfl

/-- Return through the other history costs at least one rung change too. -/
theorem some_rung {D : Bool → Table} {n : ℕ} (h : zips D n) :
    ∃ i : ℤ, -(n:ℤ) ≤ i ∧ i ≤ n ∧ (D false).rungs i ≠ (D true).rungs i := by
  by_contra no
  have same (i : ℤ) (l : -(n:ℤ) ≤ i) (r : i ≤ n) : (D false).rungs i = (D true).rungs i :=
    Classical.byContradiction fun ne => no ⟨i,l,r,ne⟩
  let delta (i : ℤ) := (D false).rails i false ^^ (D true).rails i false
  have eq (i : ℤ) (l : -(n:ℤ) ≤ i) (r : i ≤ n) : delta i = delta (i-1) := by
    have t := (D false).meets i false
    have u := (D true).meets i false
    unfold law at t u
    rw [same i l r] at t
    exact (by decide : ∀ a b c d x z : Bool,
      ((a ^^ b) ^^ x) = z → ((c ^^ d) ^^ x) = z → (b ^^ d) = (a ^^ c)) _ _ _ _ _ _ t u
  have back (j : ℕ) (le : j ≤ n) : delta j = delta (-(j:ℤ)-1) := by
    induction j with
    | zero => exact eq 0 (by omega) (by omega)
    | succ j ih =>
      rw [eq (j+1:ℕ) (by omega) (by omega),show ((j+1:ℕ):ℤ)-1 = j by omega,
        ← eq (-((j+1:ℕ):ℤ)) (by omega) (by omega),show -((j+1:ℕ):ℤ) = -(j:ℤ)-1 by omega]
      exact ih (by omega)
  have endEq := back n le_rfl
  unfold delta at endEq
  rw [h false false,h true false] at endEq
  have ne := every_cut h (-(n:ℤ)-1)
  exact ne ((by decide : ∀ a b c d : Bool, (d ^^ b) = (a ^^ c) → (a ^^ b) = (c ^^ d))
    _ _ _ _ endEq)
end VisibleSheet
