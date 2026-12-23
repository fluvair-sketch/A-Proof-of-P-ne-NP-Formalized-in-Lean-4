import DWeight
import Mathlib.Data.List.OfFn

/-! A marker-free bound for actual prefix codes. No bounded transcript
length is provided as an input. All sums and powers are natural numbers. -/
namespace KnotRoundTrip.Next.Inside.Coding
open Finset
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] {s : ℕ}

def independent (f : A → List (Fin s)) := ∀ i j, f i <+: f j → i=j

theorem clean_kraft (f : A → List (Fin s)) (h : independent f)
    (L : ℕ) (big : ∀ i, (f i).length ≤ L) :
    (∑ i, s^(L-(f i).length)) ≤ s^L := by
  let Ext := Σ i : A, Fin (L-(f i).length) → Fin s
  let vec (e : Ext) := f e.1 ++ List.ofFn e.2
  have len (e : Ext) : (vec e).length=L := by
    simp only [vec,List.length_append,List.length_ofFn,Nat.add_sub_of_le (big e.1)]
  have inj : Function.Injective vec := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    change f i ++ List.ofFn u = f j ++ List.ofFn v at eq
    have l : f i <+: f j ++ List.ofFn v := ⟨_,eq⟩
    have r : f j <+: f j ++ List.ofFn v := ⟨_,rfl⟩
    have ij : i=j := (List.prefix_or_prefix_of_prefix l r).elim (h i j) (fun t => (h j i t).symm)
    subst j
    obtain rfl := List.ofFn_injective (List.append_cancel_left eq)
    rfl
  let key (e : Ext) (j : Fin L) := (vec e)[j.val]'(by rw [len];exact j.isLt)
  have ok : Function.Injective key := by
    intro a b eq
    apply inj
    refine List.ext_getElem ((len a).trans (len b).symm) ?_
    intro i bnd _
    rw [len] at bnd
    exact congrFun eq ⟨i,bnd⟩
  have c := Fintype.card_le_of_injective _ ok
  simpa only [Ext,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin] using c

theorem clean_rate (f : A → List (Fin s)) (h : independent f) (pos : 0<s)
    {k : ℕ} (size : Fintype.card A=2^k) :
    (Fintype.card A)^(Fintype.card A) ≤ s^(∑ i, (f i).length) := by
  let D := ∑ i, (f i).length
  let n := Fintype.card A
  have large (i : A) : (f i).length ≤ D :=
    single_le_sum (f:=fun j => (f j).length) (fun _ _ => Nat.zero_le _) (mem_univ i)
  let pad (i : A) := s^(D-(f i).length)
  have a : n^n*(∏ i, pad i) ≤ (s^D)^n := by
    apply le_trans _ (Nat.pow_le_pow_left (clean_kraft f h D large) n)
    simpa only [card_univ,pad] using am univ pad k (by rwa [card_univ])
  have v : 0<∏ i, pad i := by
    unfold pad;rw [prod_pow_eq_pow_sum];exact Nat.pow_pos pos
  apply Nat.le_of_mul_le_mul_right _ v
  apply a.trans
  have eq (i) : s^(f i).length * pad i = s^D := by
    unfold pad;rw [←pow_add,Nat.add_sub_of_le (large i)]
  have e : s^D*(∏ i,pad i)=(s^D)^n := by
    change s^(∑ i, (f i).length)*(∏ i,pad i)=(s^D)^n
    rw [←prod_pow_eq_pow_sum,←prod_mul_distrib]
    simp only [eq,prod_const,card_univ,n]
    rw [prod_pow_eq_pow_sum]
  exact e.symm.le
end
end KnotRoundTrip.Next.Inside.Coding
