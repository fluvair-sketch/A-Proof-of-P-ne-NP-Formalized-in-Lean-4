import TwistSeal

/-! The two-rail model with an arbitrary error mask, on the original
interval [-n,n]. Errors are defined by the equations themselves.
The seam compares the two endpoints in the SAME history. -/
namespace FiberBalance
open TwistSeal
abbrev Rails := ℤ → Rail
def cross (u v : Rail) : Rail := fun a => u a ^^ v a
def inside (x : Rails) (r : ℤ → Bool) : Rails :=
  fun i a => (((x (i-1) a ^^ x i a) ^^ r i) ^^ charge i a)
def seam (n : ℕ) (x : Rails) : Rail := fun a =>
  x n a ^^ x (-(n:ℤ)-1) (!a)

def Interior (n : ℕ) (x : Rails) (r : ℤ → Bool) (d : Rails) :=
  ∀ i : ℤ, -(n:ℤ) ≤ i → i ≤ n → ∀ a, inside x r i a = d i a

def Possible (n : ℕ) (d : Rails) (g : Rail) :=
  ∃ x r, Interior n x r d ∧ seam n x = g

/-- A primitive of the prescribed internal violations, zero at the left end. -/
def row (n : ℕ) (d : Rails) : ℕ → Rail
  | 0 => fun _ => false
  | j+1 => cross (row n d j) (d ((j:ℤ)-n))

def prefixAt (n : ℕ) (d : Rails) (i : ℤ) := row n d (i+n+1).toNat
def accumulated (n : ℕ) (d : Rails) := prefixAt n d n
def bulk (n : ℕ) (d : Rails) := flux (accumulated n d)

theorem left (n : ℕ) (d : Rails) :
    prefixAt n d (-(n:ℤ)-1) = fun _ => false := by
  rw [prefixAt,show (-(n:ℤ)-1+n+1).toNat = 0 by omega]
  rfl

theorem advance (n : ℕ) (d : Rails) (i : ℤ) (lo : -(n:ℤ) ≤ i) (a : Bool) :
    prefixAt n d i a = (prefixAt n d (i-1) a ^^ d i a) := by
  have h : (i+n+1).toNat = (i-1+n+1).toNat+1 := by omega
  rw [prefixAt,h,row,cross,show (((i-1+n+1).toNat:ℕ):ℤ)-n=i by omega]
  rfl

theorem flux_cross (a b : Rail) : flux (cross a b) = (flux a ^^ flux b) := by
  unfold flux cross
  cases a false <;> cases a true <;> cases b false <;> cases b true <;> rfl

def change (n : ℕ) (d x : Rails) : Rails := fun i => cross (x i) (prefixAt n d i)

theorem defect (n : ℕ) (d x : Rails) (r : ℤ → Bool) (i : ℤ)
    (lo : -(n:ℤ) ≤ i) (a : Bool) :
    inside (change n d x) r i a = (inside x r i a ^^ d i a) := by
  unfold inside change cross
  rw [advance n d i lo]
  exact (by decide : ∀ u v w z b c : Bool,
    ((((u ^^ w) ^^ (v ^^ (w ^^ z))) ^^ b) ^^ c) = ((((u ^^ v) ^^ b) ^^ c) ^^ z))
      _ _ _ _ _ _

theorem endpoints (n : ℕ) (d x : Rails) :
    seam n (change n d x) = cross (seam n x) (accumulated n d) := by
  funext a
  unfold seam change cross accumulated
  rw [left]
  exact (by decide : ∀ u v w : Bool, ((u ^^ w) ^^ (v ^^ false)) = ((u ^^ v) ^^ w)) _ _ _

theorem inside_zero (x : Rails) (r : ℤ → Bool) (i : ℤ) (a : Bool) :
    inside x r i a = false ↔ law x r i a := by
  unfold inside law
  exact (by decide : ∀ u v : Bool, (u ^^ v) = false ↔ u=v) _ _

theorem signed (n : ℕ) (x : Rails) (g : Rail) :
    seam n x = g ↔ ∀ a, x n a = (x (-(n:ℤ)-1) (!a) ^^ g a) := by
  rw [funext_iff]
  exact forall_congr' fun _ =>
    (by decide : ∀ u v w : Bool, (u ^^ v) = w ↔ u = (v ^^ w)) _ _ _

theorem change_twice (n : ℕ) (d x : Rails) : change n d (change n d x) = x := by
  funext i a
  exact (by decide : ∀ u v : Bool, ((u ^^ v) ^^ v) = u) (x i a) (prefixAt n d i a)

/-- Exact obstruction and converse. The XOR is between aggregate parities,
not an assertion that only one physical site can be defective. -/
theorem prescribe (n : ℕ) (d : Rails) (g : Rail) :
    Possible n d g ↔ (flux g ^^ bulk n d) = true := by
  rw [bulk,← flux_cross,← TwistSeal.signed_iff]
  constructor
  · rintro ⟨x,r,h,e⟩
    refine ⟨change n d x,r,fun i lo hi a => ?_,(signed _ _ _).mp ?_⟩
    · rw [← inside_zero,defect _ _ _ _ _ lo,h i lo hi]
      simp
    · rw [endpoints,e]
  · rintro ⟨x,r,h,e⟩
    refine ⟨change n d x,r,fun i lo hi a => ?_,?_⟩
    · rw [defect _ _ _ _ _ lo,(inside_zero _ _ _ _).mpr (h i lo hi a)]
      simp
    · rw [endpoints,(signed _ _ _).mpr e]
      funext a
      exact (by decide : ∀ u v : Bool, ((u ^^ v) ^^ v) = u)
        (g a) (accumulated n d a)

theorem law_of_cut (n : ℕ) (x : Rails) (r : ℤ → Bool) :
    (flux (seam n x) ^^ bulk n (inside x r)) = true :=
  (prescribe _ _ _).mp ⟨x,r,fun _ _ _ _ => rfl,rfl⟩

theorem fork (n : ℕ) (x : Rails) (r : ℤ → Bool) :
    (∃ a, x n a ≠ x (-(n:ℤ)-1) (!a)) ∨
    ∃ i : ℤ, -(n:ℤ) ≤ i ∧ i ≤ n ∧ ∃ a, ¬ law x r i a := by
  by_contra! clean
  exact TwistSeal.twisted (n:=n) (x:=x) (r:=r) clean.2 clean.1

end FiberBalance
#print axioms FiberBalance.prescribe
#print axioms FiberBalance.law_of_cut
#print axioms FiberBalance.fork
