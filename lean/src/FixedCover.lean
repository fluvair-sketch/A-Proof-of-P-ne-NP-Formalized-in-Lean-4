import VarArea

/-! A finite tuple of full-length words for a single source length. -/
namespace VerifierLift.Area
noncomputable section
open Complexity Complexity.SAT Finset
open scoped Classical
variable {n s : ℕ}

theorem fixed_cover (size : n ≤ s^2) :
    ∃ A : Finset (Bin (n+1)), A.card ≤ 2^s * (n+1) ∧
      ∀ x : Bin n, List.ofFn x ∈ ThreeSAT.language → ∃ y ∈ A, accepts x y := by
  let S : Finset (Bin n) := univ.filter fun x => List.ofFn x ∈ ThreeSAT.language
  have d : Greedy.Dense (@accepts n) S (2^s) := by
    intro x hx
    exact fraction size x (mem_filter.mp hx).2
  have num : Fintype.card (Bin n) = 2^n := by rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  have few : S.card < 2^(n+1) :=
    ((card_le_univ S).trans_eq num).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  obtain ⟨D,bound,ok⟩ := Greedy.hit (@accepts n) (by positivity : 0 < 2^s) d few
  exact ⟨D,bound,fun x yes => ok x (mem_filter.mpr ⟨mem_univ _,yes⟩)⟩

end
end VerifierLift.Area
