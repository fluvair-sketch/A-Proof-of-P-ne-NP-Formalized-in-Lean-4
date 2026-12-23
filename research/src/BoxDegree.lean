/- The linear counting argument adapts Smolensky.card_le_of_forall_exists_agree,
Copyright (c) 2026 Samuel Schlesinger, Apache License 2.0. Here the basis
is restricted per row, not by total degree. -/
import BoxRows

/-! A submodule bounding each row degree separately. Multiplying by
a polynomial of total degree D adds at most D in any single row. -/
namespace KnotRoundTrip.Next.BoxParity
open Complexity Complexity.Smolensky Finset
open scoped Classical
noncomputable section
variable {r n H D : ℕ}

def per (r n H : ℕ) : Submodule (ZMod 3) (Func r n) :=
  Submodule.span (ZMod 3) (monomial '' {S : Keys r n | valid H S})

theorem pure {S : Keys r n} (q : valid H S) : monomial S∈per r n H :=
  Submodule.subset_span ⟨S,q,rfl⟩

theorem phase {S : Keys r n} (q : valid H S) : signMonomial S∈per r n H := by
  have e : signMonomial S = ∑ T∈S.powerset, monomial T := by
    funext x
    rw [signMonomial,Finset.sum_apply]
    exact Finset.prod_one_add _
  rw [e]
  exact Submodule.sum_mem _ fun t h => pure (inward (mem_powerset.mp h) q)

theorem extend (r n H D : ℕ) : per r n H * lowDegree (r*n) D ≤ per r n (H+D) := by
  rw [per,lowDegree,Submodule.span_mul_span,Submodule.span_le]
  rintro _ ⟨_,⟨s,m,rfl⟩,_,⟨t,h,rfl⟩,rfl⟩
  change monomial s*monomial t∈per r n (H+D)
  rw [monomial_mul]
  exact pure (expand m h)

def hit (G : Finset (Point r n)) (H : ℕ) (f : Func r n) :=
  ∃ p∈per r n H, ∀ x∈G, p x=f x

theorem dimension (G : Finset (Point r n)) (a : ∀ f, hit G H f) :
    G.card≤(small n H).card^r := by
  let V := box r n H
  let lift : (↥(V : Set (Keys r n)) → ZMod 3) → (↥G → ZMod 3) :=
    fun c x => ∑ T, c T * monomial T.1 x.1
  have e : {S : Keys r n | valid H S}=(V : Set (Keys r n)) := by ext S;simp [V,box]
  have m : Function.Surjective lift := by
    intro f
    obtain ⟨p,q,s⟩ := a (fun x => if h : x∈G then f ⟨x,h⟩ else 0)
    rw [per,e,Fintype.mem_span_image_iff_exists_fun] at q
    obtain ⟨c,t⟩ := q
    refine ⟨c,?_⟩
    funext x
    have v := s x.1 x.2
    rw [←t] at v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,x.2,dite_true] at v
    exact v
  have p := Fintype.card_le_of_surjective lift m
  simp only [Fintype.card_fun,ZMod.card,Fintype.card_coe,Finset.coe_sort_coe] at p
  exact ((Nat.pow_le_pow_iff_right (by decide : 1<3)).mp p).trans (capacity _ _ _)

end
end KnotRoundTrip.Next.BoxParity
