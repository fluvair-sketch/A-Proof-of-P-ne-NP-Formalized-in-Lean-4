import SingleDistanceAux

/-! A real lower witness meeting the forced discrepancies with
equality. Its old prefix agrees with that of the easy upper. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

namespace Edit
variable {n k : ℕ}
open Overall.Expand (family guard start)

def cut (n : ℕ) := beginAt n+3
def low (n i : ℕ) :=
  if i=5 then true else if cut n ≤ i ∧ i<cut n+2*n then false else high i
theorem stays (n : ℕ) : 12<cut n := by rw [cut,large];omega
theorem early (u : i≤9) (n : ℕ) :
    low n i=(if i=5 then true else high i) := by
  have v := stays n
  rw [low,ite_eq_right (show ¬(cut n ≤ i ∧ i<cut n+2*n) by omega)]

theorem lower (n : ℕ) :
    target (page n) false (issue (page n) false (low n)) := by
  have k (i) (h : i≤9) := early h n
  have s : safe (page n) false (low n) := by
    constructor
    · rw [enabled,k 3 (by decide),k 0 (by decide),k 1 (by decide),k 4 (by decide),k 6 (by decide),
        k 7 (by decide),k 8 (by decide),k 2 (by decide),k 5 (by decide)]
      simp [high]
    rw [(board n).2.2.2]
    have u : skip 3 (low n) 3=true := k 6 (by decide)
    have v : skip 3 (low n) 2=true := k 5 (by decide)
    change check n (beginAt n) (skip 3 (low n))
    refine (force u v).mpr ⟨k 9 (by decide),?_⟩
    intro j h
    have y := large n
    rw [skip,low,ite_eq_right (by omega),ite_eq_left (by unfold cut;omega)]
  refine deliver (board n).1 s ?_
  exact ⟨k 7 (by decide),k 8 (by decide),k 3 (by decide),k 0 (by decide),
    k 1 (by decide),k 4 (by decide)⟩

theorem easy_tail (l : 9≤ i) : high i=true := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' l;rfl
theorem changed (n i : ℕ) :
    high i≠low n i ↔ i=5 ∨ cut n ≤ i ∧ i<cut n+2*n := by
  by_cases e : i=5
  · subst i;simp [low,high]
  rw [low,ite_eq_right e]
  by_cases u : cut n ≤ i ∧ i<cut n+2*n
  · have := stays n
    rw [ite_eq_left u,easy_tail (by omega)];simp [u]
  rw [ite_eq_right u];simp [u,e]

end Edit

end
end KnotRoundTrip.Next.Shore.Apex.Single
