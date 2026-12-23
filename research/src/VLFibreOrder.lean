import VLFibreBase
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin

/-! At the minimal encoding length every one of the n critical
clauses has zero slack. No uncharged clause or variable remains. -/
namespace VerifierLift.Fibre
noncomputable section
open scoped Classical
open Complexity Complexity.SAT Finset
open VerifierLift.Count (cost)
abbrev Order (m : ℕ) := Equiv.Perm (Fin (m+1))
variable {m : ℕ} {φ : CNF}

theorem block_len {n : ℕ} (f : Fin n → Clause) :
    (CNF.encode (List.ofFn f)).length = ∑ i, cost (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,CNF.encode_cons,List.length_append,List.length_append,ih,
      Fin.sum_univ_succ]
    rfl

theorem minimum_sum (m : ℕ) : (∑ i : Fin (m+1), (14+2*i.val)) = len m := by
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => i),mul_comm 2,
    Finset.sum_range_id_mul_two,Nat.add_sub_cancel,len]
  ring

theorem exact_length (h : Shape m φ) (f : Fin (m+1) → Clause)
    (mem : ∀ i, f i ∈ φ) (valid : ∀ i, Critical i (f i)) (inj : Function.Injective f) :
    φ.length = m+1 := by
  have lower : m+1 ≤ φ.length := by
    have le := Fintype.card_le_of_injective
      (fun i => (⟨f i,List.mem_toFinset.mpr (mem i)⟩ : ↥φ.toFinset))
      (fun i j eq => inj (congrArg Subtype.val eq))
    rw [Fintype.card_fin,Fintype.card_coe] at le
    exact le.trans (List.toFinset_card_le φ)
  have all (i) (hi : i ∈ Finset.range (m+1)) : i ∈ Zeta.slots φ := by
    let a : Fin (m+1) := ⟨i,mem_range.mp hi⟩
    obtain ⟨l,hl,e⟩ := distinguished (valid a)
    exact List.mem_map.mpr ⟨l,List.mem_flatten.mpr ⟨_,mem a,hl⟩,e⟩
  obtain ⟨t,_,sum⟩ := Zeta.take_prescribed _ _ all
  have price := (Zeta.accounting h.1).2
  rw [h.2.1,sum] at price
  have full := minimum_sum m
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← mul_sum,Fin.sum_univ_eq_sum_range (fun i => i)] at full
  omega

private theorem permute {n : ℕ} (l : List Clause) (size : l.length = n)
    (f : Fin n → Clause) (mem : ∀ i, f i ∈ l) (inj : Function.Injective f) :
    ∃ p : Equiv.Perm (Fin n), l = List.ofFn (fun i => f (p i)) := by
  subst n
  choose pick at_pos using fun i => List.mem_iff_get.mp (mem i)
  have ip : Function.Injective pick := fun i j eq =>
    inj ((at_pos i).symm.trans ((congrArg l.get eq).trans (at_pos j)))
  let p := Equiv.ofBijective pick ip.bijective_of_finite
  have ha (i) : l.get (p i) = f i := at_pos i
  have hb : l.get = fun i => f (p.symm i) := by
    funext i
    exact (congrArg l.get (p.apply_symm_apply i)).symm.trans (ha _)
  exact ⟨p.symm,(List.ofFn_get l).symm.trans (congrArg List.ofFn hb)⟩

theorem tight (h : Shape m φ) :
    ∃ (f : Fin (m+1) → Clause) (p : Order m),
      φ = List.ofFn (fun i => f (p i)) ∧
      ∀ i, Critical i (f i) ∧ cost (f i) = 14+2*i.val := by
  choose f mem valid using critical h
  have inj : Function.Injective f := fun i j eq => uniqueness (valid i) (eq.symm ▸ valid j)
  obtain ⟨p,arr⟩ := permute φ (exact_length h f mem valid inj) f mem inj
  have eq := h.2.1
  rw [arr,block_len,Equiv.sum_comp p (fun i => cost (f i))] at eq
  refine ⟨f,p,arr,fun i => ⟨valid i,?_⟩⟩
  apply le_antisymm _ (floor (valid i))
  by_contra! excess
  have strict : (∑ i : Fin (m+1), (14+2*i.val)) < ∑ i, cost (f i) :=
    Finset.sum_lt_sum (fun j _ => floor (valid j)) ⟨i,mem_univ _,excess⟩
  rw [minimum_sum,eq] at strict
  exact (lt_irrefl _ strict).elim

end
end VerifierLift.Fibre
