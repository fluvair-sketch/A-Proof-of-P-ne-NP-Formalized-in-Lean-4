import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Subset differences without any reference to a SAT solver. -/
namespace VerifierLift.Zeta
noncomputable section
open scoped Classical
open Finset
abbrev SetN := Finset ℕ
def diff (s : SetN) (f : SetN → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, (-1:ℝ)^(s.card-t.card) * f t

theorem drop_bit {s : SetN} {i : ℕ} (hi : i ∉ s) (f : SetN → ℝ) :
    diff (insert i s) f = diff s (fun t => f (insert i t) - f t) := by
  rw [diff,sum_powerset_insert hi,← Finset.sum_add_distrib,diff]
  refine sum_congr rfl fun t ht => ?_
  have sub := mem_powerset.mp ht
  have lt := card_le_card sub
  rw [card_insert_of_notMem hi,card_insert_of_notMem (show i ∉ t from fun h => hi (sub h)),
    show s.card+1-t.card=s.card-t.card+1 by omega,
    show s.card+1-(t.card+1)=s.card-t.card by omega,pow_succ]
  ring

theorem outside {s : SetN} {i : ℕ} (hi : i ∈ s) {f : SetN → ℝ}
    (same : ∀ t, f (insert i t) = f t) : diff s f = 0 := by
  rw [← insert_erase hi,drop_bit (notMem_erase _ _) f]
  simp [diff,same]

theorem inversion (s : SetN) (f : SetN → ℝ) :
    ∑ t ∈ s.powerset, diff t f = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [diff]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi,ih]
    have eq : ∑ t ∈ s.powerset, diff (insert i t) f =
        ∑ t ∈ s.powerset, diff t (fun u => f (insert i u)-f u) :=
      sum_congr rfl fun t ht => drop_bit (fun he => hi ((mem_powerset.mp ht) he)) f
    rw [eq,ih]
    ring

theorem dual (s t : SetN) : diff t (fun u => if s ⊆ u then 1 else 0) =
    if s = t then 1 else 0 := by
  by_cases h : s = t
  · subst t
    rw [ite_eq_left rfl,diff,Finset.sum_eq_single_of_mem s (mem_powerset.mpr Subset.rfl)]
    · simp
    · intro u hu ne
      have no : ¬s ⊆ u := fun sub => ne (Subset.antisymm (mem_powerset.mp hu) sub)
      simp [no]
  rw [ite_eq_right h]
  by_cases sub : s ⊆ t
  · have miss : ¬t ⊆ s := fun e => h (Subset.antisymm sub e)
    obtain ⟨i,hi,ne⟩ := not_subset.mp miss
    apply outside hi
    intro u
    have iff' : s ⊆ insert i u ↔ s ⊆ u := by
      refine ⟨fun e j hj => ?_,fun e => e.trans (subset_insert _ _)⟩
      exact (mem_insert.mp (e hj)).resolve_left fun eq => ne (eq ▸ hj)
    simp only [iff']
  · refine sum_eq_zero fun u hu => ?_
    have no : ¬s ⊆ u := fun e => sub (e.trans (mem_powerset.mp hu))
    simp [no]

end
end VerifierLift.Zeta
