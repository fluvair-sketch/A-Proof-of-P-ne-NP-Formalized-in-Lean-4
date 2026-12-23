import ContextEndpoint

/-!
# A finite quantum ladder cannot supply an odd boundary current

The entries can be noncommuting involutions. Only operators sharing a
vertex have to commute. At each of the two new nodes on the left of a
K2,2 link, the incident product is +I, so its incoming product equals its
outgoing product. A terminal pair has incoming products I. Propagating
this equality back through consecutive square links forces the two first
outgoing operators at C3 to coincide. This is stronger than a statement
about a particular commuting-Z construction.
-/
namespace QuantumCut
variable {G : Type} [Monoid G]

/-- For the matrix [[a,b],[c,d]] of edges, equality of the two column
products implies equality of the two row products. No diagonal exchange. -/
theorem exchange (a b c d : G) (aa : a*a=1) (dd : d*d=1)
    (h : a*c=b*d) : a*b=c*d := by
  have t : c*d = a*b := by
    calc
      _ = a * (a*c) * d := by rw [← mul_assoc, aa, one_mul]
      _ = a * (b*d) * d := by rw [h]
      _ = a*b := by rw [← mul_assoc a b d, mul_assoc (a*b), dd,mul_one]
  exact t.symm

/-- A square array of binary outcomes lifted to involutory operators. -/
structure Layer (G : Type) [Monoid G] where
  e : Bool → Bool → G
  sq : ∀ i j, e i j * e i j = 1

namespace Layer

def left (A : Layer G) (i : Bool) := A.e i false * A.e i true
def right (A : Layer G) (j : Bool) := A.e false j * A.e true j

theorem backwards (A : Layer G) (h : A.right false = A.right true) : A.left false = A.left true := by
  exact exchange (A.e false false) (A.e false true) (A.e true false) (A.e true true)
    (A.sq _ _) (A.sq _ _) h
end Layer

/-- Stage n uses one initial pair of edges root i, then n links. The
balances are precisely what star commutativity and the prescribed +I at
every added vertex imply; they impose no commutation across stars. -/
theorem sealed (A : ℕ → Layer G) (n : ℕ) (root : Bool → G)
    (init : ∀ i, root i = (A 0).left i)
    (balance : ∀ k < n, ∀ i, (A k).right i = (A (k+1)).left i)
    (terminal : ∀ i, (A n).right i = 1) :
    root false = root true := by
  have carry (k : ℕ) (le : k ≤ n) (h : (A k).left false = (A k).left true) :
      (A 0).left false = (A 0).left true := by
    induction k with
    | zero => exact h
    | succ k ih =>
      apply ih (by omega)
      apply Layer.backwards
      rw [balance _ le false,balance _ le true,h]
  rw [init,init]
  exact carry n le_rfl ((A n).backwards ((terminal false).trans (terminal true).symm))

theorem unchanged_product (p : G) (root : Bool → G) (equal : root false = root true)
    (binary : root true * root true = 1) : p * root false * root true = p := by
  rw [equal,mul_assoc,binary,mul_one]
end QuantumCut
