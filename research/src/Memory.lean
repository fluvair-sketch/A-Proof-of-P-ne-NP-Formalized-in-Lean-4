import OpenRail

/-! # A return can keep either of its equalities, but never both

The result holds on the entire integer ladder, not just on the four
sample histories. There is no point at which two intact identifications
can be restored. In the other direction one can prescribe the surviving
identification at every radius independently.
-/
namespace Memory
open OpenRail TwistSeal

structure Table where
  rails : ℤ → Rail
  rungs : ℤ → Bool
  meets : ∀ i a, law rails rungs i a

def closes (X : Table) (n : ℕ) (a : Bool) := X.rails n a = X.rails (-(n:ℤ)-1) (!a)

theorem exactly_one (X : Table) (n : ℕ) : closes X n false ↔ ¬ closes X n true := by
  have h := jump (n:=n) (fun i _ _ => X.meets i)
  have f : ∀ a b c d : Bool, (a ^^ b) ≠ (c ^^ d) → (a=d ↔ b≠c) := by decide
  exact f _ _ _ _ h

def fromMask (q : Mask) (s : Seed) : Table := ⟨edge q s,rung q s,global q s⟩

def Keeps (D : ℕ → Bool → Prop) (X : Table) := ∀ n : ℕ, 0 < n → ∀ a, D n a → closes X n a

/-- Exact feasibility for commitments to the two endpoints of old edge
identities at any number of cuts. Only positive-radius cuts are used. -/
theorem feasible (D : ℕ → Bool → Prop) : (∃ X, Keeps D X) ↔
    ∀ n : ℕ, 0 < n → ¬ (D n false ∧ D n true) := by
  classical
  constructor
  · rintro ⟨X,h⟩ n hn ⟨l,r⟩
    exact (exactly_one X n).mp (h n hn _ l) (h n hn _ r)
  · intro sparse
    let q := fun n => decide (D n true)
    refine ⟨fromMask q (false,false),?_⟩
    intro n hn a ha
    apply (one_closure _ _ n hn a).mpr
    cases a
    · exact (decide_eq_false (fun h => sparse n hn ⟨ha,h⟩)).symm
    · exact (decide_eq_true ha).symm

/-- With no return memory the two sides of a fixed-cut observer can never
be inferred from the individually legal stars. Adding both equalities at
any one cut is sufficient to invalidate all complete tables. -/
theorem no_two (X : Table) (n : ℕ) : ¬ ∀ a, closes X n a := fun h =>
  (exactly_one X n).mp (h false) (h true)

noncomputable def weight (X : Table) (n : ℕ) (a : Bool) : ℚ := by
  classical
  exact if closes X n a then 1 else 0

theorem complement (X : Table) (n : ℕ) : weight X n false + weight X n true = 1 := by
  classical
  have h := exactly_one X n
  by_cases p : closes X n false
  · simp [weight,p,h.mp p]
  · have r := Classical.byContradiction (fun no => p (h.mpr no))
    simp [weight,p,r]

theorem mass {I : Type} [Fintype I] (x : I → Table) (w : I → ℚ) (n : ℕ) :
    (∑ i, w i * weight (x i) n false) + (∑ i, w i * weight (x i) n true) = ∑ i, w i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_add,complement,mul_one]

/-- Equal desired agreement probability p for both pairs of copied ports.
Each side of the disagreement bound is stated explicitly. -/
theorem upper {I : Type} [Fintype I] (x : I → Table) (w : I → ℚ) (n : ℕ) (p : ℚ)
    (yes : ∀ a, (∑ i, w i * weight (x i) n a) ≤ p)
    (no : ∀ a, (∑ i, w i * (1 - weight (x i) n a)) ≤ 1-p) :
    (∑ i, w i) ≤ 2 * min p (1-p) := by
  have left := no false
  have right := no true
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib] at left right
  have eq := mass x w n
  rw [mul_min_of_nonneg _ _ (by decide : (0:ℚ) ≤ 2)]
  exact le_min (by linarith [yes true,yes false]) (by linarith)
end Memory
