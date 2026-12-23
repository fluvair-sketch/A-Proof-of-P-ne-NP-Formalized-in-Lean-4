import FWSquareInfo

/-! Capacity at boundaries between whole odd layers. A cut k after the
    first k layers sees k² cells. The strict inequality here assumes a
    partition by consecutive intervals and no splitting of any layer. -/
namespace FinalWeave.SquareCut

theorem odd_prefix (n : ℕ) : (∑ i ∈ Finset.range n, (2*i+1)) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring

/-- Descent on x. Writing y = 2z gives the smaller pair x² = 2z². -/
theorem no_double (x y : ℕ) (pos : 0<x) : y^2 ≠ 2*x^2 := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    intro eq
    have even : 2 ∣ y := by
      by_contra no
      have form : y=2*(y/2)+1 := by omega
      have odd : y^2=4*((y/2)^2)+4*(y/2)+1 := by
        calc
          _ = (2*(y/2)+1)^2 := congrArg (fun a : ℕ => a^2) form
          _ = _ := by ring
      omega
    obtain ⟨z,rfl⟩ := even
    have next : x^2=2*z^2 := by rw [mul_pow] at eq; omega
    have up : 0<z := by
      by_contra! low
      rw [show z=0 by omega] at next
      have p : 0<x^2 := by positivity
      omega
    have less : z<x := by
      by_contra! h
      have p : 0<z^2 := by positivity
      have bigger := Nat.pow_le_pow_left h 2
      omega
    exact ih z less x up next

/-- Already the first two boundaries of an equal partition are impossible. -/
theorem no_equal {K L : ℕ} (k : ℕ → ℕ) (many : 1<K) (positive : 0<L)
    (start : k 0=0) (same : ∀ i<K, (k (i+1))^2=(k i)^2+L) : False := by
  have one : (k 1)^2=L := by
    simpa only [start,zero_pow (by decide : 2≠0),zero_add] using same 0 (by omega)
  have pos : 0<k 1 := by
    by_contra! no
    have z : k 1=0 := by omega
    rw [z] at one
    omega
  have two : (k 2)^2=(k 1)^2+L := same 1 many
  exact no_double _ _ pos (show (k 2)^2 = 2*(k 1)^2 by omega)

/-- A common cap for consecutive whole layers must have positive slack.
    Monotonicity follows from the intended use as cuts but is not needed
    for this conclusion. -/
theorem strict {K L M : ℕ} (k : ℕ → ℕ) (many : 1<K) (pos : 0<M)
    (start : k 0=0) (finish : k K=M)
    (cap : ∀ i<K, (k (i+1))^2≤(k i)^2+L) : M^2<K*L := by
  have walk (i j : ℕ) (room : i+j≤K) : (k (i+j))^2 ≤ (k i)^2+j*L := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := cap (i+j) (by omega)
      have prev := ih (by omega)
      rw [Nat.succ_mul,←Nat.add_assoc ((k i)^2) (j*L) L]
      exact step.trans (Nat.add_le_add_right prev _)
  by_contra! high
  have exactAt (i : ℕ) (le : i≤K) : (k i)^2=i*L := by
    have front := walk 0 i (by omega)
    rw [zero_add,start,zero_pow (by decide : 2≠0),zero_add] at front
    have back := walk i (K-i) (by omega)
    rw [Nat.add_sub_of_le le,finish,Nat.sub_mul] at back
    have mono := Nat.mul_le_mul_right L le
    omega
  have positive : 0<L := by
    have a := exactAt K le_rfl
    rw [finish] at a
    by_contra! n
    rw [show L=0 by omega,mul_zero] at a
    have u : 0<M^2 := by positivity
    omega
  apply no_equal k many positive start
  intro i hi
  rw [exactAt (i+1) hi,exactAt i hi.le,Nat.succ_mul]

theorem eight {a x M : ℕ} (positive : 0<M) : 8*a^2*x^2≠M^2 := by
  intro eq
  have doubled : M^2=2*(2*a*x)^2 := eq.symm.trans (by ring)
  have pos : 0<2*a*x := by
    by_contra! n
    rw [show 2*a*x=0 by omega] at doubled
    have p : 0<M^2 := by positivity
    omega
  exact no_double _ _ pos doubled

end FinalWeave.SquareCut
#print axioms FinalWeave.SquareCut.odd_prefix
#print axioms FinalWeave.SquareCut.no_double
#print axioms FinalWeave.SquareCut.no_equal
#print axioms FinalWeave.SquareCut.strict
#print axioms FinalWeave.SquareCut.eight
