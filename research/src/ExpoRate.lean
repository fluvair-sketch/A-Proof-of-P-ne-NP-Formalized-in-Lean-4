import ExpoTruth

/-! Separate the explicit exponential control even from the union
of machines with time bounded by a constant times 2^floor(n/3).
This leaves the nondeterministic status completely open. -/
namespace KnotRoundTrip.Next.Expo
open Complexity
open Complexity.TM (regCells regTape regCells_one regCells_blank)
open Tally (Act safe apply preserve)
open scoped Classical
noncomputable section

def third (n : ℕ) := 2^(n/3)

theorem cheap {r : ℕ} {t : ℕ → ℕ} (h : BigO t third) :
    ∃ k, ∀ n, k≤n → NTM.singleTapeSimTime r t n≤limit n := by
  obtain ⟨c,N,j⟩ := BigO.exists_nat_bound h
  let B := 16*(r+1)*(c+4)^2
  refine ⟨max N (3*B),fun n m => ?_⟩
  let k := n/3
  have K : B≤k := by unfold k;omega
  have a : B≤2^k := K.trans (Nat.lt_two_pow_self.le)
  have p : n+1≤4*2^k := by
    have v : k<2^k := Nat.lt_two_pow_self
    have l : n<3*(k+1) := by unfold k;omega
    omega
  have t0 : t n≤c*2^k := j _ (by omega)
  have s : t n+n+1 ≤ (c+4)*2^k := by rw [Nat.add_mul];omega
  calc
    NTM.singleTapeSimTime r t n
      = 16*(r+1)*(t n+n+1)^2 := rfl
    _ ≤ 16*(r+1)*((c+4)*2^k)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s _)
    _ = B*2^k*2^k := by unfold B;ring
    _ ≤ 2^k*2^k*2^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a)
    _ = 2^(k+k+k) := by rw [←Nat.pow_add,←Nat.pow_add]
    _ ≤ limit n := Nat.pow_le_pow_right (by decide) (by unfold k;omega)

theorem resistant {L : Language} (h : L∈DTIME third) : opposite L := by
  obtain ⟨k,M,t,p,g⟩ := h
  exact padded M p (cheap g)

theorem lower : hard∉DTIME third := fun h => not_in (resistant h) rfl
theorem strict : P⊂EXP := by
  rw [Set.ssubset_def]
  exact ⟨P_subset_EXP,fun p => slow (p exponential)⟩

end
end KnotRoundTrip.Next.Expo
