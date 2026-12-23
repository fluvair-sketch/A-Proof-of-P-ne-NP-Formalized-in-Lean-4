import ResidueLayer
import ExpoDensity

/-! Union bound over all oracle strings of length at most M. Every
query in a layer is approximated on the SAME surviving input set.
Only the query radius, not the verifier's total witness count,
enters the common error bound. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}
open Smolensky
variable {N L d : ℕ}

variable {E : Samples N} {Y : BitString N → BooleanOracle}
variable {M ℓ : ℕ}
def upto (m : ℕ) := (range (m+1)).biUnion Expo.widthSet

theorem member {m : ℕ} {v : W} : v∈upto m ↔ v.length≤m := by
  simp only [upto,mem_biUnion,mem_range,Expo.mem]
  exact ⟨fun ⟨_,l,e⟩ => by omega,fun h => ⟨_,Nat.lt_succ_of_le h,rfl⟩⟩

theorem capacity (m : ℕ) : (upto m).card≤2^(m+1) := by
  have h (n : ℕ) : (∑ z∈range n, (Expo.widthSet z).card)+1=2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,Expo.size,pow_succ];omega
  apply card_biUnion_le.trans
  have := h (m+1)
  omega

def fee (M N : ℕ) := 2^(M+1)*2^N
def rate (M ℓ : ℕ) := 2*ℓ*M

theorem step (a : good Y) (q : window (family U Y) E d (min L M))
    (b : 1≤d) (p : 1≤M) (l : 1≤ℓ) :
    ∃ F : Samples N, F.card*2^ℓ≤E.card*2^ℓ+fee M N ∧
       window (family U Y) F (rate M ℓ*d) (min (L*L) M) := by
  let m := min (L*L) M
  have t (z : W) : ∃ T : Samples N, T.card*2^ℓ≤2^N ∧
      (z.length≤m → fits (E∪T) (next d M ℓ) (fun y => family U Y y z)) := by
    by_cases c : z.length≤m
    · have r : z.length≤min L M*min L M := by
        unfold m at c
        rcases le_total L M with g|g
        · rw [min_eq_left g];exact (le_min_iff.mp c).1
        rw [min_eq_right g];exact (le_min_iff.mp c).2.trans (Nat.le_mul_of_pos_right _ p)
      obtain ⟨T,h,e⟩ := stage a q b (min_le_right _ _) p l r
      exact ⟨T,h,fun _ => e⟩
    exact ⟨∅,by simp,fun j => (c j).elim⟩
  choose T h e using t
  let V := (upto m).biUnion T
  have charge : V.card*2^ℓ≤fee M N := by
    calc
      _ ≤ (∑ z∈upto m, (T z).card)*2^ℓ := Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _z∈upto m, 2^N := by rw [sum_mul];exact sum_le_sum fun z _ => h z
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,fee]
        have k : m≤M := min_le_right _ _
        exact Nat.mul_le_mul_right _ ((capacity _).trans (Nat.pow_le_pow_right
          (by decide) (Nat.add_le_add_right k _)))
  refine ⟨E∪V,?_,fun z c => ?_⟩
  · have g := Nat.mul_le_mul_right (2^ℓ) (card_union_le E V)
    rw [add_mul] at g;omega
  have sub : T z⊆V := fun v k => mem_biUnion.mpr ⟨z,member.mpr c,k⟩
  exact (e z c).weaken (union_subset_union (Subset.refl _) sub)
    (by unfold rate next;exact le_of_eq (mul_assoc _ _ _).symm)

end
end KnotRoundTrip.Next.Residue
