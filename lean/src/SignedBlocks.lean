import RawWeight
import LocalNatural
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Full signed coefficients over disjoint blocks. The full coefficient
does not vanish for an existential quantifier, a universal quantifier or
the eight-corner parity predicate. This is a statement over the integers. -/
namespace BarrierRoundTrip.Signed
open Raw Finset
open Weave.OddCube (Corner Filling parity bitXor)
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def stack (f : (X → Bool) → Bool) (g : (Y → Bool) → Bool) (t : X × Y → Bool) :=
  f (fun x => g (fun y => t (x,y)))

theorem both [Nonempty X] (g : (X → Bool) → Bool) (b : Bool) :
    (∑ t, if g t = b then weight t else 0) =
      (-mass g) * (if b then (-1 : ℤ) else 1) := by
  cases b
  · have add : (∑ t, if g t = false then weight t else 0) + mass g = 0 := by
      apply Eq.trans _ (sum_weight X)
      rw [mass, ← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      cases g t <;> simp
    simp only [Bool.false_eq_true,↓reduceIte,mul_one]
    exact eq_neg_of_add_eq_zero_left add
  · simp [mass]

theorem compose [Nonempty Y] (f : (X → Bool) → Bool) (g : (Y → Bool) → Bool) :
    mass (stack f g) = (-mass g) ^ Fintype.card X * mass f := by
  let unc : (X → Y → Bool) ≃ (X × Y → Bool) :=
    ⟨Function.uncurry,Function.curry,fun _ => rfl,fun _ => rfl⟩
  let h := fun (s : X → Bool) (x : X) (t : Y → Bool) =>
    if g t = s x then weight t else 0
  have expand (t : X → Y → Bool) :
      (if stack f g (unc t) then weight (unc t) else 0) =
        ∑ s : X → Bool, if f s then ∏ x, h s x (t x) else 0 := by
    let u : X → Bool := fun x => g (t x)
    rw [sum_eq_single u]
    · have same : weight (unc t) = ∏ x, weight (t x) := by
        unfold weight
        exact Fintype.prod_prod_type _
      change (if f u then weight (unc t) else 0) = _
      rw [same]
      simp only [h,u,ite_true]
    · intro s _ ne
      obtain ⟨x,bad⟩ := Function.ne_iff.mp (Ne.symm ne)
      have z : h s x (t x) = 0 := ite_eq_right bad
      rw [prod_eq_zero (mem_univ x) z]
      simp
    · simp
  rw [mass,← unc.sum_comp]
  simp_rw [expand]
  rw [sum_comm,show mass f = ∑ s, if f s then weight s else 0 from rfl,mul_sum]
  apply sum_congr rfl
  intro s _
  cases e : f s with
  | false => simp
  | true =>
    simp only [ite_true]
    rw [← Fintype.prod_sum (κ:=fun _ : X => Y → Bool) (h s)]
    unfold h
    simp_rw [both]
    rw [prod_mul_distrib,prod_const,card_univ]
    rfl

def anyBit (X : Type) [Fintype X] (t : X → Bool) : Bool := decide (∃ i, t i = true)
def allBits (X : Type) [Fintype X] (t : X → Bool) : Bool := decide (∀ i, t i = true)

theorem some_mass (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    mass (anyBit X) = -1 := by
  have zero (t : X → Bool) : anyBit X t = false ↔ t = (fun _ => false) := by
    rw [anyBit,decide_eq_false_iff_not,funext_iff]
    simp
  have e := both (anyBit X) false
  simp only [zero,Bool.false_eq_true,↓reduceIte,mul_one] at e
  rw [sum_ite_eq',ite_eq_left (mem_univ _)] at e
  have h : weight (fun _ : X => false) = 1 := by simp [weight]
  rw [h] at e
  omega

theorem all_mass (X : Type) [Fintype X] [DecidableEq X] :
    mass (allBits X) = (-1 : ℤ) ^ Fintype.card X := by
  have hit (t : X → Bool) : allBits X t = true ↔ t = (fun _ => true) := by
    rw [allBits,decide_eq_true_eq,funext_iff]
  simp only [mass,hit]
  rw [sum_ite_eq',ite_eq_left (mem_univ _)]
  simp [weight]

private def sg (b : Bool) : ℤ := if b then -1 else 1
private theorem sign_pair (a b : Bool) : sg b * sg a = sg (bitXor a b) := by
  cases a <;> cases b <;> rfl

theorem parity_sign (t : Filling) : weight t = sg (parity t) := by
  change (∏ i : Bool × Bool × Bool, sg (t i)) = _
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,sign_pair]
  rfl

theorem parity_mass : mass parity = -128 := by
  have point (t : Filling) : 2 * (if parity t then weight t else 0) = weight t - 1 := by
    rw [parity_sign]
    cases parity t <;> rfl
  have eq : 2 * mass parity = 0 - 256 := by
    rw [mass,mul_sum]
    simp_rw [point]
    rw [sum_sub_distrib,sum_weight]
    have size : Fintype.card Filling = 256 := by
      change Fintype.card (Corner → Bool) = 256
      rw [Fintype.card_fun,Fintype.card_bool,show Fintype.card Corner = 8 by decide]
      rfl
    simp [size]
  omega

end
end BarrierRoundTrip.Signed

#print axioms BarrierRoundTrip.Signed.compose
#print axioms BarrierRoundTrip.Signed.some_mass
#print axioms BarrierRoundTrip.Signed.all_mass
#print axioms BarrierRoundTrip.Signed.parity_mass
