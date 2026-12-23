import BoxSizes
import ResidueDegree

/-! All predictions see the entire source. The advice may even be
chosen at the end, after seeing the free table. The cost of being
correct on all but one eighth of the rows is exponential in the
number of rows, for a common set of polynomial approximations. -/
namespace KnotRoundTrip.Next.BoxParity
open Complexity Complexity.Smolensky Finset
open scoped Classical
noncomputable section
variable {r n H D : ℕ}

open Residue (fits Samples)
variable {t : ℕ} {ι : Type*}

def wrong (f : Fin r → Point r n → Bool) (x : Point r n) :=
  univ.filter fun i => f i x≠Schnorr.xorBool n (line x i)
def exactSet (E : Samples (r*n)) (f : Fin r → Point r n → Bool) (s : Finset (Fin r)) :=
  univ.filter (fun x => x∉E ∧ wrong f x=s)

theorem exact_cap {E : Samples (r*n)} {f : Fin r → Point r n → Bool}
    (a : ∀ i, fits E D (f i)) (s : Finset (Fin r)) :
    (exactSet E f s).card≤(small n (n/2+r*D)).card^r := by
  unfold fits at a
  choose P u g using a
  let q := fun i => if i∈s then 1-P i else P i
  have d : ∀ i, q i∈lowDegree (r*n) D := by
    intro i;unfold q;split
    · exact one_sub_mem_lowDegree (u _)
    exact u _
  apply joint d
  intro x p i
  obtain ⟨v,k⟩ := (mem_filter.mp p).2
  have e : i∈s ↔ f i x≠Schnorr.xorBool n (line x i) := by rw [←k];simp [wrong]
  unfold q
  split
  · rename_i ne
    rw [Pi.sub_apply,Pi.one_apply,g i x v]
    exact (by decide : ∀ a b : Bool, a≠b → 1-bitVal a=bitVal b) _ _ (e.mp ne)
  rename_i z
  rw [g i x v,not_not.mp (mt e.mpr z)]

def covered (E : Samples (r*n)) (f : ι → Fin r → Point r n → Bool)
    (A : Finset ι) (k : ℕ) :=
  (A ×ˢ small r k).biUnion fun z => exactSet E (f z.1) z.2

theorem many {E : Samples (r*n)} {A : Finset ι} {f : ι → Fin r → Point r n → Bool}
    (v : ∀ a∈A, ∀ i, fits E D (f a i)) (b : A.card≤2^t)
    (z : r=16*t) (u : 100*(r*D+1)^2≤n+1) :
    3^t*(covered E f A (2*t)).card≤2^(r*n) := by
  let l := (small n (n/2+r*D)).card^r
  have m : (covered E f A (2*t)).card ≤ (A ×ˢ small r (2*t)).card*l := by
    apply card_biUnion_le_card_mul
    exact fun _ s => exact_cap (v _ (mem_product.mp s).1) _
  rw [card_product] at m
  exact (Nat.mul_le_mul_left _ (m.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ b)))).trans (adequate z u)

theorem evades {E : Samples (r*n)} {A : Finset ι} {f : ι → Fin r → Point r n → Bool}
    (v : ∀ a∈A, ∀ i, fits E D (f a i)) (b : A.card≤2^t) (h : 1≤t)
    (z : r=16*t) (u : 100*(r*D+1)^2≤n+1) (e : 8*E.card≤2^(r*n)) :
    ∃ x∉E, ∀ a∈A, 2*t<(wrong (f a) x).card := by
  have k := (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : t≠0) (3:ℕ))).trans (many v b z u)
  have c : (univ : Finset (Point r n)).card=2^(r*n) := by simp [Point,BitString]
  have l : 0<2^(r*n) := by positivity
  by_contra! w
  have all : (univ : Finset (Point r n))⊆E∪covered E f A (2*t) := by
    intro x _
    by_cases p : x∈E
    · exact mem_union_left _ p
    obtain ⟨a,m,d⟩ := w x p
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨(a,wrong (f a) x),mem_product.mpr ⟨m,mem_filter.mpr ⟨mem_univ _,d⟩⟩,
      mem_filter.mpr ⟨mem_univ _,p,rfl⟩⟩)
  have g := (card_le_card all).trans (card_union_le _ _)
  omega

end
end KnotRoundTrip.Next.BoxParity
