import KnotInventory
import VLInventoryRatio

/-! Tie the linking statistics to the two fixed source tensors.
At a perfectly classifying level the rank of the new links can be
exponential although the difference of ranks is identically zero. -/
namespace KnotRoundTrip.Target
open VerifierLift.Inventory
open KnotRoundTrip.Inventory
open Complexity PNP
open scoped Classical
noncomputable section

def count (k L : ℕ) := ((enlargedLink k L).rank-(base L).rank)/2

theorem exact (k L : ℕ) : count k L=defect k L := by
  rw [count,gain];omega

theorem observable (k L : ℕ) :
    number (self L)=number (shared k L)*2^(height L*count k L) ∧
    (∀ d, Above k L d ↔ (base L).rank+2*d < (enlargedLink k L).rank) ∧
    (0<count k L ↔ ∃ i : Row L,
      (¬∃ w, base L (.inl (.inl i)) (.inr (.inr (i,w)))=1) ∧
      (∃ w, enlargedLink k L (.inl (.inl i)) (.inr (.inr (i,w)))=1)) := by
  rw [exact]
  refine ⟨ratio k L,gap k L,?_⟩
  simp_rw [new_centre]
  rw [defect,Finset.card_pos]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨⟨i,(wrong.mp h).1⟩,h⟩
  · rintro ⟨i,h⟩
    exact ⟨i.val,h⟩

theorem under_equality (eq : P=NP) :
    ∃ k, (∀ L, (base L).rank=(enlargedLink k L).rank ∧
      number (self L)=number (shared k L)) ∧
    ∀ n, 2*2^(14*n) ≤ (enlargedLink k (14*n+1)-base (14*n+1)).rank + 2*alphabet k := by
  obtain ⟨k,z⟩ := criterion.2.mp eq
  refine ⟨k,fun L => ?_,fun n => ?_⟩
  · rw [gain,ratio,z];simp
  · have h := (separation_of_counts k n).2
    rw [z (14*n+1)] at h
    simpa only [mul_zero,zero_add] using h

theorem final (t : ℕ) :
    (ArithmeticTransfer.SourceTransfer ↔ ∀ r, ¬Reader.Reads t r) ∧
    ((∀ r, ¬Reader.Reads t r) ↔ ∀ k, ∃ L, 0<count k L) ∧
    ((∀ k, ∃ L, 0<count k L) ↔ P≠NP) ∧
    ((P≠NP) ↔ ∀ k, ∀ p : Polynomial ℕ, ∀ N, ∃ L≥N, p.eval L<count k L) ∧
    (∀ L, ∃ k, ∀ h≥k, count h L=0) := by
  simp only [exact]
  have h := (Reader.boundary t).2.1
  exact ⟨h,h.symm.trans criterion.1,criterion.1.symm.trans BarrierRoundTrip.Positive.Lap.r1_strength,
    equivalence.symm,finite_column⟩

end
end KnotRoundTrip.Target
