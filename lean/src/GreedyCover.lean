import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! A deterministic covering lemma. If every input is hit by a
1/B fraction of possible probes, B greedy choices halve the remaining
population, and Bk choices cover fewer than 2^k inputs. -/
namespace VerifierLift.Greedy
noncomputable section
open Finset
open scoped Classical
variable {X Y : Type} [Fintype Y] [Nonempty Y] {B k : ℕ}
variable (P : X → Y → Prop)

def Dense (S : Finset X) (B : ℕ) :=
  ∀ x ∈ S, Fintype.card Y ≤ B*(univ.filter (P x)).card

omit [Nonempty Y] in
theorem subset {S T : Finset X} (d : Dense P S B) (st : T ⊆ S) :
    Dense P T B := fun x h => d x (st h)

theorem choose {S : Finset X} (d : Dense P S B) :
    ∃ y, S.card ≤ B*(S.filter fun x => P x y).card := by
  by_contra! bad
  have h : (∑ y : Y, B*(S.filter fun x => P x y).card) < ∑ _y : Y, S.card :=
    sum_lt_sum_of_nonempty univ_nonempty (fun y _ => bad y)
  have eq (y : Y) : (S.filter fun x => P x y).card =
      ∑ x ∈ S, if P x y then 1 else 0 := by simp
  simp_rw [eq] at h
  rw [← Finset.mul_sum,Finset.sum_comm,Finset.mul_sum] at h
  simp only [Finset.sum_boole,Nat.cast_id] at h
  have both := sum_le_sum d
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at both
  exact (not_lt_of_ge both) h

theorem rounds {S : Finset X} (d : Dense P S B) (k : ℕ) :
    ∃ (T : Finset X) (A : Finset Y), T ⊆ S ∧ A.card ≤ k ∧
      k*T.card + B*T.card ≤ B*S.card ∧ ∀ x ∈ S, x ∉ T → ∃ y ∈ A, P x y := by
  induction k with
  | zero => exact ⟨S,∅,by simp⟩
  | succ k ih =>
    obtain ⟨T,A,ts,sz,bound,all⟩ := ih
    obtain ⟨y,good⟩ := choose P (subset P d ts)
    let R := T.filter (fun x => ¬ P x y)
    let U := T.filter (fun x => P x y)
    have div : U.card + R.card = T.card := card_filter_add_card_filter_not (s:=T) (fun x => P x y)
    have sub : R ⊆ T := filter_subset _ _
    have le := card_le_card sub
    refine ⟨R,insert y A,sub.trans ts,(card_insert_le _ _).trans (Nat.succ_le_succ sz),?_,?_⟩
    · calc
        _ = k*R.card + R.card + B*R.card := by rw [Nat.succ_mul]
        _ ≤ k*T.card + B*U.card + B*R.card :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left k le)
            (le.trans good)) le_rfl
        _ = k*T.card + B*T.card := by rw [add_assoc,← Nat.mul_add,div]
        _ ≤ _ := bound
    · intro x xs xr
      by_cases xt : x ∈ T
      · exact ⟨y,mem_insert_self _ _,Classical.byContradiction fun no => xr (mem_filter.mpr ⟨xt,no⟩)⟩
      · obtain ⟨z,hz,p⟩ := all x xs xt
        exact ⟨z,mem_insert_of_mem hz,p⟩

theorem hit {S : Finset X} (pos : 0 < B) (d : Dense P S B) (small : S.card < 2^k) :
    ∃ A : Finset Y, A.card ≤ B*k ∧ ∀ x ∈ S, ∃ y ∈ A, P x y := by
  induction k generalizing S with
  | zero =>
    have e : S = ∅ := card_eq_zero.mp (by simpa using small)
    exact ⟨∅,by simp [e]⟩
  | succ k ih =>
    obtain ⟨T,A,ts,sz,half,all⟩ := rounds P d B
    rw [← Nat.mul_add] at half
    have half' := Nat.le_of_mul_le_mul_left half pos
    rw [pow_succ] at small
    obtain ⟨R,len,cover⟩ := ih (subset P d ts) (by omega)
    refine ⟨R∪A,(card_union_le _ _).trans ?_,fun x xs => ?_⟩
    · rw [Nat.mul_succ]
      exact Nat.add_le_add len sz
    · by_cases xt : x ∈ T
      · obtain ⟨y,hy,p⟩ := cover _ xt
        exact ⟨y,mem_union_left _ hy,p⟩
      · obtain ⟨y,hy,p⟩ := all x xs xt
        exact ⟨y,mem_union_right _ hy,p⟩

end
end VerifierLift.Greedy
