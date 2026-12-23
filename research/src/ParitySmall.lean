import ParityCircuit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Every finite promise of fewer than 2^k nonzero tables permits k
linear tests and at most k-1 ANDs. Masks are chosen once for the
promise. Neither the length of a mask nor accesses to its inputs are
charged by this model.
-/
namespace VerifierLift.Parity
noncomputable section
open scoped Classical
open Finset
variable {I : Type} [Fintype I]

private abbrev dualFinite (I : Type) [Fintype I] : Fintype (Test (I → F)) :=
  Fintype.ofInjective (fun l : Test (I → F) => fun x => l x)
    (by intro a b h; exact LinearMap.ext (fun x => congrFun h x))

private theorem half_point [Fintype (Test (I → F))] (x : I → F) (hx : x ≠ 0) :
    2 * (univ.filter (fun l : Test (I → F) => l x = 0)).card ≤
      Fintype.card (Test (I → F)) := by
  have some : ∃ i, x i ≠ 0 := by
    by_contra! no
    exact hx (funext no)
  obtain ⟨i,hi⟩ := some
  let p : Test (I → F) := LinearMap.proj i
  let pred := fun l : Test (I → F) => l x = 0
  have le : (univ.filter pred).card ≤ (univ.filter (fun l => ¬ pred l)).card := by
    refine card_le_card_of_injOn (fun l => l+p) ?_ ?_
    · intro l h
      have e : l x = 0 := (mem_filter.mp h).2
      apply mem_filter.mpr
      exact ⟨mem_univ _,by simp [pred,e,p,hi]⟩
    · exact fun _ _ _ _ e => add_right_cancel e
  have total := card_filter_add_card_filter_not (s:=univ) pred
  rw [card_univ] at total
  change 2 * (univ.filter pred).card ≤ _
  omega

theorem halve (S : Finset (I → F)) (hn : 0 ∉ S) :
    ∃ l : Test (I → F), 2*(S.filter fun v => l v = 0).card ≤ S.card := by
  let _ := dualFinite I
  let U := (univ : Finset (Test (I → F)))
  have bound : (∑ l ∈ U, 2*(S.filter fun v => l v = 0).card) ≤
      ∑ _l ∈ U, S.card := by
    have toggle (l : Test (I → F)) : (S.filter fun v => l v = 0).card =
        ∑ v ∈ S, if l v = 0 then 1 else 0 := by simp
    simp_rw [toggle]
    rw [← Finset.mul_sum,Finset.sum_comm,Finset.mul_sum]
    have swap : (∑ _l ∈ U, S.card) = ∑ _v ∈ S, U.card := by
      rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm]
    rw [swap]
    refine sum_le_sum fun v hv => ?_
    simp only [Finset.sum_boole,Nat.cast_id]
    exact half_point v (fun eq => hn (eq ▸ hv))
  by_contra! no
  exact (not_lt_of_ge bound) (sum_lt_sum_of_nonempty univ_nonempty (fun l _ => no l))

theorem separating {k : ℕ} (S : Finset (I → F))
    (hn : 0 ∉ S) (small : S.card < 2^k) :
    ∃ L : List (Test (I → F)), L.length = k ∧ ∀ x ∈ S, ¬ ZeroOn L x := by
  induction k generalizing S with
  | zero =>
    have e : S = ∅ := Finset.card_eq_zero.mp (by simpa using small)
    exact ⟨[],rfl,by simp [e]⟩
  | succ k ih =>
    obtain ⟨l,le⟩ := halve S hn
    let T := S.filter fun v => l v = 0
    have ht : 0 ∉ T := fun h => hn (mem_filter.mp h).1
    have lt : T.card < 2^k := by
      rw [pow_succ] at small
      change 2*T.card ≤ _ at le
      omega
    obtain ⟨L,len,test⟩ := ih T ht lt
    refine ⟨l::L,by simp [len],fun x hx h => test x ?_ h.tail⟩
    exact mem_filter.mpr ⟨hx,h l (by simp)⟩

theorem promise_bound {k : ℕ} (D : Set (I → F)) (S : Finset (I → F))
    (cover : ∀ x ∈ D, x ∈ S) (small : S.card < 2^k) : Solves D (k-1) := by
  obtain ⟨L,len,hL⟩ := separating (k:=k) (S.erase 0) (notMem_erase _ _)
    (card_erase_le.trans_lt small)
  apply (characterization _ _).mpr
  refine ⟨L,by omega,fun x hx hz => ?_⟩
  by_contra ne
  exact hL x (mem_erase.mpr ⟨ne,cover x hx⟩) hz

theorem short_description {X : Type} [Fintype X] {k : ℕ} (f : X → I → F)
    (few : Fintype.card X ≤ 2^k) : Solves (Set.range f) k := by
  apply promise_bound (k:=k+1) _ (univ.image f) _ _
  · rintro _ ⟨x,rfl⟩
    exact mem_image_of_mem _ (mem_univ x)
  · rw [pow_succ]
    have h := card_image_le (s:=univ) (f:=f)
    rw [card_univ] at h
    have hp : 0 < 2^k := by positivity
    omega

end
end VerifierLift.Parity
