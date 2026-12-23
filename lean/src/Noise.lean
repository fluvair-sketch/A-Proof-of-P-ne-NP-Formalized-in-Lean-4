import Memory
import FourSections

/-! # A quantitative distinction between single-port and joint memory

Comparison of the two endpoint copies of ONE old return is one context.
No context jointly measures the comparisons of the two lanes. At each
vertex take the uniform parity law, and at every comparison use fair bits
with agreement probability p. All distributions in this file are finite
rational ensembles; the upper bound at one cut also applies to measures.
-/
namespace Noise
open TwistSeal OpenRail Memory Finset
open scoped Classical
noncomputable section

abbrev Pair := Bool × Bool

def slot (X : Table) (i : ℤ) (a : Bool) : Star := (X.rails (i-1) a, X.rungs i, X.rails i a)

def pair (X : Table) (n : ℕ) (a : Bool) : Pair := (X.rails n a, X.rails (-(n:ℤ)-1) (!a))

def chance (p : ℚ) (v : Pair) : ℚ := if v.1 = v.2 then p/2 else (1-p)/2

def dominated {I : Type} [Fintype I] (p : ℚ) (x : I → Table) (w : I → ℚ) :=
  (∀ j, 0 ≤ w j) ∧
  (∀ i a t, (∑ j, if slot (x j) i a = t then w j else 0) ≤ (if pass i a t then (1:ℚ)/4 else 0)) ∧
  ∀ n : ℕ, 0<n → ∀ a v, (∑ j, if pair (x j) n a = v then w j else 0) ≤ chance p v

private theorem event_decomp (X : Table) (n : ℕ) (a : Bool) (w : ℚ) :
    w * weight X n a = (if pair X n a = (false,false) then w else 0) +
      (if pair X n a = (true,true) then w else 0) ∧
    w * (1-weight X n a) = (if pair X n a = (false,true) then w else 0) +
      (if pair X n a = (true,false) then w else 0) := by
  cases h : X.rails n a <;> cases k : X.rails (-(n:ℤ)-1) (!a) <;>
    simp [weight,closes,pair,h,k]

theorem bound {I : Type} [Fintype I] {p : ℚ} {x : I → Table} {w : I → ℚ}
    (ok : dominated p x w) : (∑ i, w i) ≤ 2 * min p (1-p) := by
  have c := ok.2.2 1 (by decide)
  apply upper x w 1 p
  · intro a
    have h := add_le_add (c a (false,false)) (c a (true,true))
    rw [← sum_add_distrib] at h
    simp_rw [← (event_decomp _ _ _ _).1] at h
    simpa [chance] using h
  · intro a
    have h := add_le_add (c a (false,true)) (c a (true,false))
    rw [← sum_add_distrib] at h
    simp_rw [← (event_decomp _ _ _ _).2] at h
    simpa [chance] using h

/-- Each fixed return pair has all four outcomes with multiplicity two
in this ensemble. Use the two constant, complementary prescriptions. -/
abbrev Atom := Bool × Seed
def source (j : Atom) : Table := fromMask (fun _ => j.1) j.2

private def sample (e a : Bool) (j : Atom) : Pair :=
  let v := if e then j.2.1 else j.2.1 ^^ j.2.2
  ((v ^^ j.1) ^^ a, v)

private theorem sample_eq (n : ℕ) (hn : 0<n) (a : Bool) (j : Atom) :
    pair (source j) n a = sample (decide (n%2=0)) a j := by
  have neg : -(n:ℤ)-1 < 0 := by omega
  have pos : 0 < (n:ℤ) := by omega
  have idx : (-(-(n:ℤ)-1)-1).toNat = n := by omega
  simp only [pair,source,fromMask,edge,stripe,ite_eq_right (ne_of_gt pos),
    ite_eq_right (not_lt_of_ge pos.le),ite_eq_right neg.ne,ite_eq_left neg,
    idx,Int.toNat_natCast,decide_eq_true pos.le,decide_eq_false (not_le_of_gt neg),
    Bool.false_and,Bool.xor_false,Bool.true_and,sample,pattern,decide_eq_true_eq]

private theorem frequency (e a : Bool) (v : Pair) :
    (∑ j : Atom, if sample e a j = v then (1:ℕ) else 0) = 2 := by
  simp only [Atom,Seed,Fintype.sum_prod_type,Fintype.sum_bool]
  rcases v with ⟨x,y⟩
  revert e a x y
  decide

private theorem star_once (b : Bool) (i : ℤ) (a : Bool) (t : Star) (h : pass i a t) (w : ℚ) :
    (∑ s : Seed, if slot (source (b,s)) i a = t then w else 0) = w := by
  obtain ⟨s,eq,uniq⟩ := (FourSections.exact (fun _ => b) i a t).mp h
  have same (v) : slot (source (b,v)) i a = t ↔ v=s :=
    ⟨fun e => uniq v e,fun e => e.symm ▸ eq⟩
  simp_rw [same]
  simp

private theorem both_twice (n : ℕ) (hn : 0<n) (a : Bool) (v : Pair) (w : ℚ) :
    (∑ j : Atom, if pair (source j) n a = v then w else 0) = 2*w := by
  simp_rw [sample_eq n hn]
  let N : ℕ := ∑ j : Atom, if sample (decide (n%2=0)) a j = v then 1 else 0
  have size : N = 2 := frequency _ _ _
  calc
    _ = (N : ℚ) * w := by
      unfold N
      simp only [Nat.cast_sum,Finset.sum_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]
    _ = _ := by rw [size];norm_num

/-- Each atom has weight min(p,1-p)/4; total 2 min(p,1-p). -/
theorem optimal (p : ℚ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    ∃ w : Atom → ℚ, dominated p source w ∧ (∑ j, w j) = 2*min p (1-p) := by
  let m := min p (1-p)
  have l : m ≤ p := min_le_left _ _
  have r : m ≤ 1-p := min_le_right _ _
  have pos : 0 ≤ m := le_min lo (by linarith)
  refine ⟨fun _ => m/4,⟨fun _ => by linarith,?_,?_⟩,?_⟩
  · intro i a t
    by_cases h : pass i a t
    · rw [ite_eq_left h,Fintype.sum_prod_type,Fintype.sum_bool,star_once _ _ _ _ h,star_once _ _ _ _ h]
      linarith
    · have no (j : Atom) : slot (source j) i a ≠ t := by
        rintro rfl
        exact h ((source j).meets i a)
      simp [h,no]
  · intro n hn a v
    rw [both_twice n hn,chance]; split <;> linarith
  · change _ = 2*m
    rw [sum_const,card_univ,show Fintype.card Atom=8 by decide,nsmul_eq_mul];push_cast;ring
end
end Noise
