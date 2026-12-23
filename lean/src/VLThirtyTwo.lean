import VLInterpolation

/-!
Concrete scale. Length 32 forces either one clause of variable-index
sum 9 or two clauses of sum 2. Test only 2^10 possible subsets.
This finite cardinality computation is reduced by the Lean kernel.
-/
namespace VerifierLift.Zeta
noncomputable section
open Finset Complexity Complexity.SAT

def shortFaces : Finset SetN := (range 10).powerset.filter fun s =>
  (s.card ≤ 3 ∧ (∑ i ∈ s, i) ≤ 9 ∧ (s.card=3 → (∑ i ∈ s, i)=9)) ∨
  (s.card ≤ 6 ∧ (∑ i ∈ s, i) ≤ 2 ∧ (s.card=6 → (∑ i ∈ s, i)=2))

theorem thirtyTwo : faces 32 = shortFaces := by
  ext s
  rw [criterion,shortFaces,mem_filter,mem_powerset]
  constructor
  · rintro ⟨c,t,eq,le,lim,full⟩
    have pos : 0 < c := by
      by_contra! bad
      have z : s = ∅ := card_eq_zero.mp (by omega)
      subst s
      have h := full (by simp;omega)
      rw [sum_empty] at h
      omega
    have cases : (c = 1 ∧ t = 9) ∨ (c = 2 ∧ t = 2) := by omega
    constructor
    · intro i hi
      have h := single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hi
      rw [mem_range]
      omega
    · rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨le,lim,full⟩
      · exact Or.inr ⟨le,lim,full⟩
  · rintro ⟨_,u|v⟩
    · exact ⟨1,9,rfl,u⟩
    · exact ⟨2,2,rfl,v⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
theorem small_count : shortFaces.card = 43 := by decide +kernel

theorem sixty_two : dimension 32 = 62 := by
  rw [dimension,thirtyTwo,small_count]

theorem ex32 : ∀ V ∈ ({ThreeSAT.Witness,Range.R} : Set (Source.Word → Source.Word → Prop)),
    IsLeast {r | Batch.Four (Batch.panel 32 V) r} 62 ∧
    Batch.Charged (Batch.panel 32 V) 24 456 1032 ∧
    ∀ a b, Batch.Charged (Batch.panel 32 V) 24 a b → 1488 ≤ a+b := by
  have h : Enough 32 6 24 := by rw [Enough,sixty_two];decide
  have th := both h (by decide)
  rw [sixty_two,thirtyTwo,small_count] at th
  exact th

end
end VerifierLift.Zeta
