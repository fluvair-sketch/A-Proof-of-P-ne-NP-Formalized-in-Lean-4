import RingTopology

/-! # Exchange histories rather than asking one history to be fixed

The two-lap graph is the connected degree-two cover obtained by swapping
both lane and sheet on the return. It is not the original scalar scenario.
There is a canonical free involution on ALL open solutions. This keeps
every old identified port of the cover, for every radius at the same time.
-/
namespace TwoLaps
open OpenRail TwistSeal Memory

/-- Reflect the ladder, swap lanes, and compensate the odd root exactly
once. The central rung is the only one that changes sign under reflection. -/
def other (X : Table) : Table where
  rails i a := X.rails (-i-1) (!a)
  rungs i := X.rungs (-i) ^^ decide (i=0)
  meets i a := by
    have e := X.meets (-i) (!a)
    have neg : decide (-i=0) = decide (i=0) := decide_eq_decide.mpr (by omega)
    unfold law charge at e ⊢
    rw [neg] at e
    simp only [show -(i-1)-1 = -i by omega]
    exact (by decide : ∀ u v r z b : Bool,
      ((u ^^ v) ^^ r) = (z && (!b)) → ((v ^^ u) ^^ (r ^^ z)) = (z && b)) _ _ _ _ _ e

theorem square (X : Table) : other (other X) = X := by
  have h : (other (other X)).rails = X.rails := by
    funext i a
    change X.rails (-(-i-1)-1) (!(!a)) = _
    rw [show -(-i-1)-1 = i by omega,Bool.not_not]
  have r : (other (other X)).rungs = X.rungs := by
    funext i
    simp only [other,neg_neg,neg_eq_zero]
    cases X.rungs i <;> cases decide (i=0) <;> rfl
  have ext (Y Z : Table) (e : Y.rails = Z.rails) (f : Y.rungs = Z.rungs) : Y=Z := by
    cases Y;cases Z;simp only at e f;subst_vars;rfl
  exact ext _ _ h r

theorem opposite (X : Table) : (other X).rungs 0 = !(X.rungs 0) := by
  simp [other]

theorem no_fixed (X : Table) : other X ≠ X := by
  intro eq
  have h := opposite X
  rw [eq] at h
  exact (by decide : ∀ c : Bool, c ≠ !c) _ h

/-- Both copies are complete, and at every cut each return has a single
value between its two endpoints on opposite sheets. -/
def pairOf (X : Table) (sheet : Bool) := if sheet then other X else X

def zips (D : Bool → Table) (n : ℕ) := ∀ sheet a : Bool,
  (D sheet).rails n a = (D (!sheet)).rails (-(n:ℤ)-1) (!a)

theorem all_radii (X : Table) (n : ℕ) : zips (pairOf X) n := by
  intro s a
  cases s
  · change X.rails n a = X.rails (-(-(n:ℤ)-1)-1) (!(!a))
    rw [Bool.not_not,show -(-(n:ℤ)-1)-1=n by omega]
  · rfl

theorem no_descent {D : Bool → Table} {n : ℕ} (h : zips D n) :
    ¬ ∀ i a, (D false).rails i a = (D true).rails i a := by
  intro eq
  exact no_two (D false) n fun a => (h false a).trans (eq _ _).symm

/-- With opposite-sheet gluing at ALL cuts, including the formal middle
cut, the second history is determined. For cuts n≥1 only, the two missing
central links cannot be recovered from gluing alone. -/
theorem mirror {D : Bool → Table} (h : ∀ n, zips D n) :
    (D true).rails = (other (D false)).rails := by
  funext i a
  by_cases pos : 0 ≤ i
  · have e := h i.toNat true a
    rw [Int.toNat_of_nonneg pos] at e
    exact e
  · let n := (-i-1).toNat
    have e := h n false (!a)
    rw [show (n:ℤ) = -i-1 by unfold n;omega,show -(-i-1)-1 = i by omega,Bool.not_not] at e
    exact e.symm

/-- Reflection permutes the set of legal triples of the two sites. -/
def site (X : Table) (i : ℤ) (a : Bool) : Star :=
  (X.rails (i-1) a, X.rungs i, X.rails i a)

def reverse (i : ℤ) (t : Star) : Star := (t.2.2,t.2.1 ^^ decide (i=0),t.1)

theorem reflects (X : Table) (i : ℤ) (a : Bool) :
    site (other X) i a = reverse i (site X (-i) (!a)) := by
  unfold site other reverse
  simp only [show -(i-1)-1 = -i by omega]

theorem involutive (i : ℤ) : Function.Involutive (reverse i) := by
  rintro ⟨l,r,t⟩
  simp only [reverse]
  cases r <;> cases decide (i=0) <;> rfl

theorem four (q : Mask) (b : Bool) (i : ℤ) (a : Bool) (t : Star) :
    pass i a t ↔ ∃! s : Seed, site (pairOf (fromMask q s) b) i a = t := by
  cases b
  · exact FourSections.exact q i a t
  · constructor
    · intro ok
      have inv : pass (-i) (!a) (reverse i t) := by
        unfold pass charge reverse at *
        simp only [neg_eq_zero]
        exact (by decide : ∀ l r u z a : Bool,
          ((l ^^ u) ^^ r) = (z && a) → ((u ^^ l) ^^ (r ^^ z)) = (z && !a)) _ _ _ _ _ ok
      obtain ⟨s,hit,uniq⟩ := (FourSections.exact q _ _ _).mp inv
      refine ⟨s,?_,?_⟩
      · change site (other (fromMask q s)) i a = t
        rw [reflects]
        change reverse i (star q s (-i) (!a)) = t
        rw [hit];exact involutive i t
      · intro u e
        apply uniq u
        change site (other (fromMask q u)) i a = t at e
        rw [reflects] at e
        rw [← e];exact (involutive i _).symm
    · rintro ⟨s,e,_⟩
      subst t
      exact (pairOf (fromMask q s) true).meets i a
end TwoLaps
