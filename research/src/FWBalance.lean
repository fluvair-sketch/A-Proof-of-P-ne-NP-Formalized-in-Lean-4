import FWCore
import OwnPortReadout

/-! Exact equality on the board is compatible with a negative loop made
using the very same dialogue.  The move below is local to the given board.
It is not asserted to be a uniform solver on all short words. -/
namespace FinalWeave.Cube
open Complexity Complexity.TM
open CoastlineQ.Own CoastlineQ.Own.Port PNP.Replay
open KnotRoundTrip.Next KnotRoundTrip.Next.Feedback.Native
open scoped Classical
noncomputable section
variable {E r h : ℕ} (b : Board E)

def nextSlot (i : Slot E) : Slot E :=
  if v : i.val + 1 < 2^E then ⟨i.val+1,v⟩ else ⟨0,Nat.two_pow_pos E⟩

theorem different (positive : 0 < E) (i : Slot E) : nextSlot i ≠ i := by
  have m : 1 < 2^E := Nat.one_lt_two_pow (by omega)
  unfold nextSlot
  split <;> intro eq <;> have u := congrArg Fin.val eq <;> dsimp at u <;> omega

def indexFor (y : W) : Slot E :=
  Function.extend b.row nextSlot (fun _ => ⟨0,Nat.two_pow_pos E⟩) y
def shift (y : W) := (b.codes (indexFor b y)).encode

theorem shift_ok (positive : 0 < E) (y : W) :
    agrees b.page (shift b y) [y] := by
  refine ⟨b.short _,fun z hz => ?_⟩
  rw [List.mem_singleton.mp hz]
  apply (cell b (indexFor b y) y).mpr
  intro e
  have u := congrArg (indexFor b) e
  rw [show indexFor b (b.row (indexFor b y)) = nextSlot (indexFor b y)
        from b.distinct.extend_apply _ _ _] at u
  exact different positive _ u.symm

theorem same_reader {d : Dialogue Bool r h} (ok : ∀ i, d.call (b.codes i).encode = b.row i)
    (positive : 0 < E) :
    (∀ y, agrees b.page (shift b y) [y] ∧
      ¬demand b.page (shift b y) (d.call (shift b y))) ∧
    (∀ i, d.call (shift b (b.row i)) = b.row (nextSlot i)) ∧
    ∃ u : Feedback.Native.Ring (Shore.width b.page) (shift b) d.call, Twist u := by
  have answer (y : W) : d.call (shift b y) = b.row (indexFor b y) := ok _
  have failed (y : W) : ¬demand b.page (shift b y) (d.call (shift b y)) :=
    fun pass => (cell b (indexFor b y) _).mp pass (answer y)
  have nf : ¬∃ x, operation (Shore.width b.page) (shift b) d.call x = x := by
    rintro ⟨x,fixed⟩
    have len : (d.call (shift b (word x))).length=Shore.width b.page :=
      (congrArg List.length (answer _)).trans (b.width _)
    have e : d.call (shift b (word x)) = word x :=
      (raw len).symm.trans (congrArg word fixed)
    exact failed (word x) ((shift_ok b positive _).2 _ (List.mem_singleton.mpr e))
  obtain ⟨u⟩ := raw_ring nf
  exact ⟨fun y => ⟨shift_ok b positive y,failed y⟩,
    fun i => (answer _).trans (congrArg b.row (b.distinct.extend_apply _ _ i)),u,twist u⟩

/-- A single board-language reader precedes every scale. The decision
tree and the cyclic shift can depend on the public board. -/
theorem balance_and_twist :
    ∃ q : PNP.Transfer.Reader, Fill.solvesAll q ∧
    ∀ (E : ℕ) (b : Board E) (r h : ℕ), 0 < E → 2^E = 2^h*(r+1) →
    ∃ d : Dialogue Bool r h, b.solves q.answers d ∧ b.Balanced Finset.univ d ∧
      (∀ y, agrees b.page (shift b y) [y] ∧
        ¬demand b.page (shift b y) (d.call (shift b y))) ∧
      (∀ i, d.call (shift b (b.row i)) = b.row (nextSlot i)) ∧
      ∃ u : Feedback.Native.Ring (Shore.width b.page) (shift b) d.call, Twist u := by
  obtain ⟨q,g,solver⟩ := CoastlineQ.Own.Port.unconditional
  refine ⟨q,g,fun E b r h positive eq => ?_⟩
  obtain ⟨d,w⟩ := (solver E b r h).mpr eq.le
  exact ⟨d,w,b.forced_order w eq,same_reader b (d:=d) w.2 positive⟩

end
end FinalWeave.Cube
#print axioms FinalWeave.Cube.balance_and_twist
