import FiberCost

/-! Unconditional cost versus effective cost. The screen is allowed to
look at the original SAT input x and a proposed address a, and may
compute the whole public compiled formula g(x). Its response is not
required to give the name of its retained address. -/
namespace BarrierRoundTrip.Thread
open Complexity
open Shores (SAT3 span repeated)
open Stars (W)
open scoped Classical
noncomputable section

def Public (d : W → W → Bool) :=
  FPPred (fun z => d (pairFst z) (pairSnd z) = true)

def Budget (g : W → W) (k : ℕ) :=
  ∃ d, Public d ∧ ∀ x, single x (d x) ∧ cost x (g x) (d x) ≤ k

def NonemptyBudget (g : W → W) (k : ℕ) :=
  ∃ d, Public d ∧ ∀ x, retained x (d x) ∧ cost x (g x) (d x) ≤ k

theorem relax {g : W → W} {k : ℕ} (h : Budget g k) : NonemptyBudget g k := by
  obtain ⟨d,p,all⟩ := h
  refine ⟨d,p,fun x => ?_⟩
  obtain ⟨⟨a,ha,_⟩,price⟩ := all x
  exact ⟨⟨a,ha⟩,price⟩

def standard (x a : W) := decide (a=repeated x false)

theorem cheap : Public standard := by
  have cmp := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP (Shores.repeated_fp false))
  exact cmp.of_iff fun _ => decide_eq_true_iff.symm

theorem standard_single (x : W) : single x (standard x) := by
  refine ⟨repeated x false,⟨allowed.mpr List.length_replicate,decide_eq_true rfl⟩,?_⟩
  exact fun _ p => of_decide_eq_true p.2

theorem standard_price {x y : W} (ok : Built x y) :
    cost x y (standard x) = if x ∈ SAT3 then 4 else 2 := by
  have mem : repeated x false ∈ ports x := allowed.mpr List.length_replicate
  rw [exact_cost ok]
  by_cases sat : x ∈ SAT3
  · have eq : extras x y (standard x) = {repeated x false} := by
      ext a
      simp only [extras,Finset.mem_filter,standard,decide_eq_true_eq,Finset.mem_singleton]
      exact ⟨fun p => p.2.1,fun e => by
        subst a
        exact ⟨mem,rfl,fun hit => (zero_iff ok).mp hit sat⟩⟩
    rw [eq,Finset.card_singleton,ite_eq_left sat]
  · have eq : extras x y (standard x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a h
      obtain ⟨_,t,no⟩ := Finset.mem_filter.mp h
      have e : a = repeated x false := of_decide_eq_true t
      exact no (e.symm ▸ (zero_iff ok).mpr sat)
    rw [eq,Finset.card_empty,ite_eq_right sat]

theorem cost_four {g : W → W} (ok : ∀ x, Built x (g x)) : Budget g 4 := by
  refine ⟨standard,cheap,fun x => ⟨standard_single x,?_⟩⟩
  rw [standard_price (ok x)]
  split <;> decide

theorem cost_two {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x))
    (eq : P = NP) : Budget g 2 := by
  let d := fun x => marked (g x)
  have fpTest := (middle_iff.mpr eq).comp
    (mem_FP_pair (mem_FP_comp pairFst_mem_FP fp) pairSnd_mem_FP)
  have good : Public d := fpTest.of_iff (fun t => by
    simp only [d,Function.comp_apply,middle_eq])
  exact ⟨d,good,fun x => ⟨(attained (ok x)).1.2,(attained (ok x)).1.1.le⟩⟩

theorem force {g : W → W} (ok : ∀ x, Built x (g x)) {k : ℕ} (low : k<4)
    (give : NonemptyBudget g k) : P = NP := by
  obtain ⟨d,p,all⟩ := give
  have exactHere (x) : cost x (g x) (d x) = 2 := by
    have le := (all x).2
    rw [exact_cost (ok x)] at le ⊢
    omega
  have at_zero (x) : d x (repeated x false)=true ∨ d x (flip (repeated x false))=true
      ↔ x ∉ SAT3 :=
    (exact_pair (ok x) _ (exactHere x) (all x).1 _ List.length_replicate).symm.trans
      (zero_iff (ok x))
  have see {a : W → W} (ha : a ∈ FP) : FPPred (fun x => d x (a x)=true) := by
    unfold Public at p
    apply (p.comp (mem_FP_pair id_mem_FP ha)).of_iff
    intro x
    simp only [pairFst_pair,pairSnd_pair,id_eq]
  have both := (see (Shores.repeated_fp false)).or
    (see (mem_FP_comp (Shores.repeated_fp false) public_flip))
  apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  exact both.not.of_iff fun x => (not_congr (at_zero x)).trans not_not

theorem classify {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) (k : ℕ) :
    (Budget g k ↔ 2 ≤ k ∧ (4 ≤ k ∨ P = NP)) ∧ (NonemptyBudget g k ↔ Budget g k) := by
  have lower : NonemptyBudget g k → 2 ≤ k ∧ (4 ≤ k ∨ P = NP) := by
    intro h
    have le : 2 ≤ k := by
      obtain ⟨d,_,each⟩ := h
      have e := (each []).2
      rw [exact_cost (ok [])] at e
      omega
    exact ⟨le,or_iff_not_imp_left.mpr fun notLarge =>
      force ok (Nat.lt_of_not_ge notLarge) h⟩
  have monotone {j : ℕ} (le : j ≤ k) (h : Budget g j) : Budget g k := by
    obtain ⟨d,p,each⟩ := h
    exact ⟨d,p,fun x => ⟨(each x).1,(each x).2.trans le⟩⟩
  have upper : 2 ≤ k ∧ (4 ≤ k ∨ P = NP) → Budget g k := by
    rintro ⟨le,large|eq⟩
    · exact monotone large (cost_four ok)
    · exact monotone le (cost_two fp ok eq)
  exact ⟨⟨fun h => lower (relax h),upper⟩,⟨fun h => upper (lower h),relax⟩⟩

theorem worst_case {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    (∀ d, Public d → (∀ x, retained x (d x)) →
      ∃ x, 4 ≤ cost x (g x) (d x)) ↔ P ≠ NP := by
  constructor
  · intro h eq
    obtain ⟨d,p,all⟩ := relax (cost_two fp ok eq)
    obtain ⟨x,bad⟩ := h d p (fun x => (all x).1)
    exact (by decide : ¬4≤2) (bad.trans (all x).2)
  · intro ne d p keep
    by_contra! bad
    exact ne (force ok (show 3<4 by decide) ⟨d,p,fun x => ⟨keep x,by have := bad x;omega⟩⟩)

end
end BarrierRoundTrip.Thread
#print axioms BarrierRoundTrip.Thread.standard_price
#print axioms BarrierRoundTrip.Thread.classify
#print axioms BarrierRoundTrip.Thread.worst_case
