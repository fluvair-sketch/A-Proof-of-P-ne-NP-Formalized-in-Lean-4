import SingleDistanceWidth
import SingleDistanceMin

/-! The charged positions are the actual zero-based positions
in the ordinary finite witness word, including header and payload. -/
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

open Finset
def upper (n : ℕ) := issue (page n) true high
def repair (n : ℕ) := issue (page n) false (low n)
def edits (n : ℕ) (w : Bits) := (range (size (page n))).filter fun i =>
  Assignment.get (upper n) i≠Assignment.get w i
def positions (n : ℕ) :=
  insert (Overall.N (page n)) (insert (6+Overall.N (page n)) (Ico (offset n) (offset n+2*n)))

theorem number (n : ℕ) : (positions n).card=2*n+2 := by
  have a : 6+Overall.N (page n)<offset n := by rw [offset,large];omega
  have e : 6+Overall.N (page n)∉Ico (offset n) (offset n+2*n) :=
    fun x => not_le.mpr a (mem_Ico.mp x).1
  have g : Overall.N (page n)∉insert (6+Overall.N (page n)) (Ico (offset n) (offset n+2*n)) := by
    simp only [mem_insert,mem_Ico];omega
  rw [positions,card_insert_of_notMem g,card_insert_of_notMem e,Nat.card_Ico]
  omega

theorem printed (i : ℕ) (k : i+1+Overall.N z<size z) (b : Bool) (u : TotalAssignment) :
    Assignment.get (issue z b u) (i+1+Overall.N z)=u i :=
  (Assignment.ofFn_get _ k).trans (Overall.Expand.joins _ _ _ (i+1))

theorem necessary (g : target (page n) false w) : positions n⊆edits n w := by
  have e := high_ticket (board n).1
  have q := before n
  have r := large n
  have b : offset n=beginAt n+4+Overall.N (page n) := rfl
  obtain ⟨v,k⟩ := forced (truth g)
  intro i t
  simp only [positions,mem_insert,mem_Ico] at t
  rcases t with rfl|rfl|t
  · apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega),fun k => Bool.false_ne_true
      (g.2.1.symm.trans (k.symm.trans e.2.1))⟩
  · have y := printed 5 (z:=page n) (by omega) true high
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),fun k =>
      Bool.false_ne_true (y.symm.trans (k.trans v))⟩
  have l : i<size (page n) := by omega
  let j := i-offset n
  have t₀ : i=beginAt n+j+3+1+Overall.N (page n) := by unfold j;omega
  have key : j<2*n := by unfold j;omega
  rw [t₀] at l ⊢
  have x := (printed (beginAt n+j+3) l true high).trans (easy_tail (by omega))
  exact mem_filter.mpr ⟨mem_range.mpr l,fun hit =>
    Bool.false_ne_true ((k j key).symm.trans (hit.symm.trans x))⟩

theorem optimal (n : ℕ) : edits n (repair n)=positions n := by
  apply Finset.Subset.antisymm _ (necessary (lower n))
  intro i y
  obtain ⟨l,u⟩ := mem_filter.mp y
  change Assignment.get (upper n) i≠Assignment.get (repair n) i at u
  have x := mem_range.mp l
  simp only [positions,mem_insert,mem_Ico]
  rcases lt_trichotomy i (Overall.N (page n)) with h|h|h
  · apply False.elim
    apply u
    rw [upper,repair,issue,issue,encode,encode,Assignment.ofFn_get _ x,Assignment.ofFn_get _ x]
    simp [join,Overall.Expand.join,h]
  · exact .inl h
  let j := i-(Overall.N (page n)+1)
  have v : i=j+1+Overall.N (page n) := by unfold j;omega
  rw [v] at x u
  rw [upper,repair,printed _ x,printed _ x,changed] at u
  unfold offset
  unfold cut at u
  omega

theorem sharp (n : ℕ) :
    target (page n) true (upper n) ∧ target (page n) false (repair n) ∧
    (edits n (repair n)).card=2*n+2 ∧
    ∀ w, target (page n) false w → 2*n+2≤(edits n w).card := by
  refine ⟨high_ticket (board n).1,lower n,by rw [optimal,number],fun w k => ?_⟩
  exact (number n).symm.trans_le (card_le_card (necessary k))

end Edit

end
end KnotRoundTrip.Next.Shore.Apex.Single
