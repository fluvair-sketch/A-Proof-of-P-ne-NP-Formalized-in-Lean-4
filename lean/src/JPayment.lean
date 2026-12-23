import JProduct
import BReplay

/-! The same diagonal coordinate mask, including both rails, arbitrary
precision q, and the Laurent polynomial calculated from the four guards. -/
namespace KnotRoundTrip.Next.Jones.Laurent.Payment
open Complexity BarrierRoundTrip PNP.Replay Brunnian
open Stars (W)
open Positive.Lap (mask ledger)
open scoped Classical
noncomputable section

def book (f : W → W) (x : W) : L :=
  ∑ i : Slot (3*Shores.span x), difference (Ledger.guard f x (Positive.Lap.word i))

theorem exact (f : W → W) (x : W) :
    Coefficient (book f x) (Ledger.sum8 f x) :=
  sum Finset.univ (fun i : Slot (3*Shores.span x) => Ledger.guard f x (Positive.Lap.word i))

theorem split (f : W → W) (x : W) (q : ℕ) :
    ∃! c : ℤ, Coefficient (book f x) c ∧
      48*((((ledger f x).first.price q):ℤ)-q*2^(3*Shores.span x))=q*c ∧
      48*((ledger f x).second.price q:ℤ)= -(q*c) ∧
      (ledger f x).total q=q*2^(3*Shores.span x) := by
  obtain ⟨l,r,t,_⟩ := Ledger.arithmetic f x q
  exact ⟨Ledger.sum8 f x,⟨exact _ _,l,r,t⟩,fun _ p => unique p.1 (exact _ _)⟩

theorem exists_iff (f : W → W) (x : W) :
    book f x≠0 ↔ x∈Positive.Lap.cheaper f := by
  rw [←Ledger.tension,Ledger.tally]
  by_cases e : 0<(mask f x).card
  · have q := exact f x
    rw [Ledger.tally] at q
    exact iff_of_true (nonzero q (by omega)) (by omega)
  have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos e)
  have b : book f x=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have no : i∉mask f x := by rw [empty];exact Finset.notMem_empty _
    exact (Laurent.exact _).1.mpr ((Ledger.exact f x i).1.mpr no)
  exact iff_of_false (not_not.mpr b) (by omega)

theorem question :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ∀ f∈FP, ∃ x, book f x≠0) ∧
    (Complexity.P ≠ Complexity.NP ↔ ∀ f∈FP, ∃ x, book f x≠0) := by
  simp_rw [exists_iff]
  exact ⟨Positive.Lap.criterion.1,Positive.Lap.criterion.2.symm⟩

end
end KnotRoundTrip.Next.Jones.Laurent.Payment
