import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite version of the coding argument. No real logarithms and
no assumption that crossing sequences are prefix-free. The extra
letter is an explicit end marker. -/
namespace KnotRoundTrip.Next.Inside.Coding
open Finset
open scoped Classical
noncomputable section

variable {A : Type}

theorem am_pair (x y : ℕ) : 4*x*y≤(x+y)^2 := by
  have v : (4:ℤ)*(x:ℤ)*y≤((x:ℤ)+y)^2 := by
    nlinarith [sq_nonneg ((x:ℤ)-y)]
  exact_mod_cast v

theorem glue {n x y p q : ℕ} (l : n^n*p ≤ x^n) (r : n^n*q ≤ y^n) :
    (n+n)^(n+n)*(p*q) ≤ (x+y)^(n+n) := by
  calc
    _ = 4^n*((n^n*p)*(n^n*q)) := by
      rw [pow_add,←two_mul n,mul_pow]
      rw [show (4:ℕ)=2^2 by decide,pow_right_comm (2:ℕ) 2 n]
      ring
    _ ≤ 4^n*(x^n*y^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul l r)
    _ = (4*x*y)^n := by rw [mul_pow,mul_pow,mul_assoc]
    _ ≤ ((x+y)^2)^n := Nat.pow_le_pow_left (am_pair x y) n
    _ = _ := by rw [←pow_mul,two_mul]

theorem am (s : Finset A) (f : A → ℕ) (k : ℕ) (sz : s.card=2^k) :
    s.card^s.card * (∏ i∈s, f i) ≤ (∑ i∈s, f i)^s.card := by
  induction k generalizing s with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp (by simpa using sz)
    simp
  | succ k ih =>
    rw [pow_succ,Nat.mul_two] at sz
    obtain ⟨u,h,e⟩ := exists_subset_card_eq (s:=s) (n:=2^k) (by omega)
    have q : (s \ u).card=2^k := by rw [card_sdiff_of_subset h,sz,e];omega
    have left := ih (s \ u) q
    have right := ih u e
    rw [q] at left
    rw [e] at right
    rw [sz,←prod_sdiff h,←sum_sdiff h]
    exact glue left right

theorem geometric (s L : ℕ) :
    (∑ i∈range L, s^i*(s+1)^(L-(i+1))) + s^L=(s+1)^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have e (i : ℕ) (h : i∈range L) :
        s^i*(s+1)^(L+1-(i+1))=(s+1)*(s^i*(s+1)^(L-(i+1))) := by
      have c := mem_range.mp h
      rw [show L+1-(i+1)=L-(i+1)+1 by omega,pow_succ];ring
    rw [sum_range_succ,sum_congr rfl e,← mul_sum,Nat.sub_self,pow_zero,mul_one,
      pow_succ s,pow_succ (s+1),←ih];ring

theorem same_length (s : ℕ) (T : Finset (List (Fin s))) (n : ℕ) :
    (T.filter (fun q => q.length=n)).card ≤ s^n := by
  let S := T.filter (fun q => q.length=n)
  let index (w : ↥S) (i : Fin n) := w.val[i.val]'(by
    have e := (mem_filter.mp w.property).2;omega)
  have inj : Function.Injective index := by
    intro u v h
    have a := (mem_filter.mp u.property).2
    have b := (mem_filter.mp v.property).2
    refine Subtype.ext (List.ext_getElem (a.trans b.symm) ?_)
    intro i k _
    exact congrFun h ⟨i,by omega⟩
  have p := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at p
  exact p

theorem kraft (s L : ℕ) (T : Finset (List (Fin s))) (bound : ∀ w∈T, w.length < L) :
    (∑ w∈T, (s+1)^(L-(w.length+1))) ≤ (s+1)^L := by
  have h : ∀ w∈T, List.length w∈range L := fun w m => mem_range.mpr (bound w m)
  calc
    _ = ∑ j∈range L, ∑ _∈T.filter (fun w => w.length=j), (s+1)^(L-(j+1)) :=
      (sum_fiberwise_of_maps_to' h (fun j => (s+1)^(L-(j+1)))).symm
    _ ≤ ∑ j∈range L, s^j*(s+1)^(L-(j+1)) := by
      refine sum_le_sum (fun j _ => ?_)
      rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      exact Nat.mul_le_mul_right _ (same_length s T j)
    _ ≤ _ := (Nat.le_add_right _ _).trans_eq (geometric _ _)

end
end KnotRoundTrip.Next.Inside.Coding
