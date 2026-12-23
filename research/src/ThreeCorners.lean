import OneEquation

/-! # Opening precisely the 111 corner

The first theorem checks the local four-row lift. The second checks the
NOR implementation used before making the final three replicas. The last
statements split one set of public weights into two target fibers and give
the exact denominator argument for the minimum of three changed rows.
-/
namespace ThreeCorners
open K15Code

def odd (x y z : Bool) : Prop := (bit x+bit y+bit z=1 ∨ bit x+bit y+bit z=3)

def openClause (a b c : Bool) (r : Bool × Bool × Bool × Bool × Bool) : Prop :=
  let (s,t,z,u,w) := r
  bit a + bit s + bit t=1 ∧ bit s + bit (!b) + bit z=1 ∧
  odd t (!c) u ∧ bit t + bit b + bit w=1

def openFill (a b c : Bool) :=
  let s := (!a) && b
  let t := (!a) && (!b)
  (s,t,b && !s,xor t c,(!t) && (!b))

theorem open_unique (a b c : Bool) (r : Bool × Bool × Bool × Bool × Bool) :
    openClause a b c r ↔ r=openFill a b c := by
  rcases r with ⟨s,t,z,u,w⟩;unfold openClause odd openFill
  cases a <;> cases b <;> cases c <;> cases s <;> cases t <;>
    cases z <;> cases u <;> cases w <;> decide

theorem closed_again (a b c : Bool) :
    gadget a b c (openFill a b c) ↔ (a || b || c)=true := by
  rw [firstTrue];cases a <;> cases b <;> cases c <;> decide

def norRows (a b : Bool) (r : Bool × Bool × Bool × Bool × Bool) : Prop :=
  let (s,z,w,t,d) := r
  bit a + bit s + bit t=1 ∧ bit s + bit (!b) + bit z=1 ∧
  bit t + bit b + bit w=1 ∧ bit t + bit d=1

theorem nor_gate (a b : Bool) (r : Bool × Bool × Bool × Bool × Bool) :
    norRows a b r ↔ r=((!a) && b,a && b,a && (!b),!(a || b),a || b) := by
  rcases r with ⟨s,z,w,t,d⟩;unfold norRows
  cases a <;> cases b <;> cases s <;> cases z <;> cases w <;>
    cases t <;> cases d <;> decide

theorem terminal (y : Bool) : odd true y y ∧ (read13b (hit true y y)=true ↔ y=false) := by
  rw [K15Code.exact];cases y <;> unfold odd <;> decide

/-- Sum of row counts on a cubic board; N=3m and k is the number of 111 rows. -/
theorem sharp (m weight k : ℕ) (count : 3*weight=3*m+2*k) :
    (weight=m ↔ k=0) ∧ (k=0 ∨ 3 ≤ k) ∧ (k=3 → weight=m+2) := by omega

/-- Under the stated lift hypotheses, a single original instance's two
target values identify opposite output fibers, including no-instances. -/
theorem split {X Y : Type} (lift : X → Y) (score : Y → ℕ) (ok : X → Bool)
    (b g : ℕ) (pos : 0 < g)
    (balance : ∀ x, score (lift x)=if ok x then b else b+g)
    (cover : ∀ y, (score y=b ∨ score y=b+g) → ∃ x, lift x=y) :
    (∀ y, score y=b ↔ ∃ x, ok x=true ∧ lift x=y) ∧
    (∀ y, score y=b+g ↔ ∃ x, ok x=false ∧ lift x=y) := by
  constructor
  · intro y;constructor
    · intro e;obtain ⟨x,rfl⟩ := cover y (Or.inl e)
      refine ⟨x,?_,rfl⟩;rw [balance] at e;split at e
      · assumption
      · omega
    · rintro ⟨x,gx,rfl⟩;simp [balance,gx]
  · intro y;constructor
    · intro e;obtain ⟨x,rfl⟩ := cover y (Or.inr e)
      refine ⟨x,?_,rfl⟩;rw [balance] at e;split at e
      · omega
      · simp_all
    · rintro ⟨x,gx,rfl⟩;simp [balance,gx]
end ThreeCorners
