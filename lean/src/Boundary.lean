import DoubleRail

/-! # The missing boundary term and one moving test

This is a statement about a board, NOT a claim that a public solver can
select the board of a hidden witness. All slots are ordinary Boolean data.
-/
namespace Boundary
open MagicGrid DoubleRail

def cut (X : Board) (i : ℕ) :=
  (X.link i false false ^^ X.link i false true) ^^ (X.link i true false ^^ X.link i true true)

def total (X : Board) : ℕ → Bool
  | 0 => move X.core
  | n+1 => total X n ^^ cut X n

/-- Two adjacent cuts balance if their intervening vertices both pass. -/
theorem step (X : Board) (i : ℕ) (ok : ∀ a, okAt X (.level i a)) : cut X i = cut X (i+1) := by
  have incident (a : Bool) : (X.link i false a ^^ X.link i true a) =
      (X.link (i+1) a false ^^ X.link (i+1) a true) := by
    have h := ok a
    change (false ^^ ((X.link i false a ^^ X.link i true a) ^^
      (X.link (i+1) a false ^^ X.link (i+1) a true))) = false at h
    exact (by decide : ∀ t s : Bool, (false ^^ (t ^^ s)) = false → t=s) _ _ h
  have cross : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  rw [cut,cut,cross,incident false,incident true]

theorem zero_end (X : Board) {N : ℕ} (endAt : bounded N X) : cut X N = false := by
  unfold cut
  simp [endAt.2 _ le_rfl]

theorem right_root (X : Board) (ports : ∀ j, X.link 0 true j = false) (l : legal true X) :
    total X 1 = true := by
  have c0 : parity (see X.core (true,0)) = false := by
    have h := l (.base (true,0)) rfl
    simpa [okAt,parityOf,DoubleRail.read,want,hub,target] using h
  have c1 : parity (see X.core (true,1)) = false := by
    have h := l (.base (true,1)) rfl
    simpa [okAt,parityOf,DoubleRail.read,want,hub,target] using h
  have c2 : (parity (see X.core (true,2)) ^^ (X.link 0 false false ^^ X.link 0 false true)) = true := by
    have h := l (.base hub) rfl
    simpa [okAt,parityOf,DoubleRail.read,want,hub,target] using h
  rw [total,total,move,same_total]
  change ((((parity (see X.core (true,0))) ^^ parity (see X.core (true,1))) ^^
      parity (see X.core (true,2))) ^^ cut X 0) = true
  simpa only [cut,c0,c1,ports,Bool.false_xor,Bool.xor_false] using c2

theorem left_root (X : Board) (l : legal false X) : total X 0 = false := by
  apply MagicGrid.reads
  intro i
  have h := l (.base (false,i)) rfl
  simpa [okAt,parityOf,DoubleRail.read,want,hub] using h

private theorem cancels (X : Board) (i : ℕ) (h : cut X i = cut X (i+1)) :
    total X (i+2) = total X i := by
  rw [total,total,h]
  exact (by decide : ∀ a b : Bool, ((a ^^ b) ^^ b) = a) _ _

theorem left (X : Board) (l : legal false X) (r : ℕ) : total X (2*r) = false := by
  induction r with
  | zero => exact left_root _ l
  | succ r ih =>
    rw [Nat.mul_succ,cancels]
    · exact ih
    · exact step _ _ (fun a => l _ (by unfold arm; simp))

theorem right (X : Board) (ports : ∀ j, X.link 0 true j = false) (l : legal true X) (r : ℕ) :
    total X (2*r+1) = true := by
  induction r with
  | zero => exact right_root _ ports l
  | succ r ih =>
    rw [show 2*(r+1)+1=(2*r+1)+2 by omega,cancels]
    · exact ih
    · exact step _ _ (fun a => l _ (by simp only [arm]; exact decide_eq_true (by omega)))

/-- At every finite stage ALL legal histories, not merely the two routed
ones, reveal the same phase on a given side. -/
theorem reads (X : Board) (b : Bool) (r : ℕ)
    (bound : bounded (2*r) X) (h : legal b X) : total X (2*r) = b := by
  cases b
  · exact left X h r
  · have p := right X bound.1 h r
    rw [total,zero_end _ bound,Bool.xor_false] at p
    exact p

theorem no_finite (X : Board) (r : ℕ) (bound : bounded (2*r) X) :
    ¬ (legal false X ∧ legal true X) := by
  rintro ⟨l,h⟩
  exact Bool.false_ne_true ((reads X _ _ bound l).symm.trans (reads X _ _ bound h))

/-- With no outer boundary, every complete solution must send odd flux
across every cut, starting at C3. The defect cannot be removed by any
finite-support adjustment. -/
theorem leak (X : Board) (ports : ∀ j, X.link 0 true j = false)
    (all : ∀ v, okAt X v) (r : ℕ) : cut X r = true := by
  induction r with
  | zero =>
    have h := right_root X ports (fun v _ => all v)
    rw [total,left_root X (fun v _ => all v),Bool.false_xor] at h
    exact h
  | succ r ih => exact (step X r (fun _ => all _)).symm.trans ih

theorem infinite_exact (u : Route) :
    (∀ v, okAt (ray u) v) ∧ (∀ r, cut (ray u) r = true) ∧ ¬ ∃ N, bounded N (ray u) := by
  have c := leak (ray u) (by intro j; simp [ray,edge,source]) (ray_all u)
  refine ⟨ray_all u,c,?_⟩
  rintro ⟨N,h⟩
  exact Bool.false_ne_true ((zero_end _ h).symm.trans (c N))
end Boundary
