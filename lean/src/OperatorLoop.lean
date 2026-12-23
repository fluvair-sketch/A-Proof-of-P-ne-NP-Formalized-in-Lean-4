import DynamicEndpoint

/-!
# A half-twist matters for products in an operator algebra

The two parallel rail observables need NOT commute: they are disjoint.
The common rung acts on both. A negative product occurs at the lower star
of the central column only. z represents the scalar sign -I. We use no
anticommutation postulate. It follows from the twisted identification.
-/
namespace OperatorLoop
variable {G : Type} [Monoid G]

structure Model (G : Type) [Monoid G] where
  z : G
  nontrivial : z ≠ 1
  central : ∀ x, x*z=z*x
  sq : z*z=1
  top : ℤ → G
  bottom : ℤ → G
  bar : ℤ → G
  t2 : ∀ i, top i * top i = 1
  b2 : ∀ i, bottom i * bottom i = 1
  r2 : ∀ i, bar i * bar i = 1
  localB : ∀ i, bar i * bottom (i-1) = bottom (i-1) * bar i
  localT : ∀ i, bar i * top (i-1) = top (i-1) * bar i
  advanceT : ∀ i, top i = top (i-1) * bar i
  advanceB : ∀ i, bottom i = (if i=0 then z else 1) * (bottom (i-1) * bar i)

namespace Model
variable (M : Model G)

def product (i : ℤ) := M.top i * M.bottom i

theorem transport (i : ℤ) : M.product i = (if i=0 then M.z else 1) * M.product (i-1) := by
  have factor (x : G) : x * (if i=0 then M.z else 1) = (if i=0 then M.z else 1) * x := by
    split
    · exact M.central _
    · simp
  unfold product
  rw [M.advanceT i,M.advanceB i,← mul_assoc, factor, mul_assoc]
  rw [← mul_assoc (M.top (i-1) * M.bar i),mul_assoc (M.top (i-1)), M.localB,
    ← mul_assoc (M.top (i-1)),mul_assoc (M.top (i-1) * M.bottom (i-1)),M.r2,mul_one]

theorem circuit (n : ℕ) : M.product n = M.z * M.product (-(n:ℤ)-1) := by
  induction n with
  | zero => simpa using M.transport 0
  | succ n ih =>
    have a := M.transport ((n+1 : ℕ) : ℤ)
    have b := M.transport (-(n:ℤ)-1)
    rw [ite_eq_right (by omega),one_mul,show ((n+1 : ℕ) : ℤ)-1 = n by omega] at a
    rw [ite_eq_right (by omega),one_mul,show -(n:ℤ)-1-1 = -((n+1 : ℕ) : ℤ)-1 by omega] at b
    rw [a,ih,b]

theorem unequal (i : ℤ) : M.product i ≠ M.z * M.product i := by
  intro h
  have f := congrArg (fun x => x * M.bottom i * M.top i) h
  simp only [product, mul_assoc] at f
  have e : M.bottom i * (M.bottom i * M.top i) = M.top i := by rw [← mul_assoc,M.b2,one_mul]
  rw [e,M.t2,mul_one] at f
  exact M.nontrivial f.symm

theorem straight_impossible (n : ℕ) (a : M.top n = M.top (-(n:ℤ)-1))
    (b : M.bottom n = M.bottom (-(n:ℤ)-1)) : False := by
  have e := M.circuit n
  unfold product at e
  rw [a,b] at e
  exact M.unequal _ e

theorem twisted (n : ℕ) (a : M.top n = M.bottom (-(n:ℤ)-1))
    (b : M.bottom n = M.top (-(n:ℤ)-1)) :
    M.top n * M.bottom n = M.z * (M.bottom n * M.top n) := by
  have e := M.circuit n
  unfold product at e
  rw [← b,← a] at e
  exact e

theorem cannot_commute (n : ℕ) (a : M.top n = M.bottom (-(n:ℤ)-1))
    (b : M.bottom n = M.top (-(n:ℤ)-1)) : M.top n * M.bottom n ≠ M.bottom n * M.top n := by
  intro commute
  have e := M.twisted n a b
  rw [← commute] at e
  exact M.unequal n e
end Model
end OperatorLoop
