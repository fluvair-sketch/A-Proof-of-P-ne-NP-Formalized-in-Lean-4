import Online
import SixReceipts

/-! # Sequential commitments versus a menu fixed in advance

An observer asks for one line and its private check at a time. To keep the
same answer on both sides the check must be zero. Cells already committed
may not be changed. A legal prefix needs a simultaneous realization, not
just compatible last answers. -/
namespace Commitment
open MagicGrid Online SixReceipts
open scoped Classical
noncomputable section

def paired (D : Finset Context) (X Y : Grid) :=
  ∀ c ∈ D, logLine false X c = logLine true Y c

theorem check {D : Finset Context} {X Y : Grid} (h : paired D X Y) :
    passes D X ∧ keeps D X Y := by
  have raw : keeps D X Y := fun c hc => congrArg Prod.fst (h c hc)
  refine ⟨fun c hc => ?_,raw⟩
  have same : flag false c X = flag true c Y := congrArg Prod.snd (h c hc)
  apply (both c X).mp
  have f : flag true c X = flag true c Y := by
    unfold flag ok
    rw [raw c hc]
  exact Prod.ext rfl (same.trans f.symm)

theorem realize {D : Finset Context} {X : Grid} (h : passes D X) : paired D X X :=
  fun c hc => (both c X).mpr (h c hc)

def records (D : Finset Context) (X Z : Grid) := ∀ c ∈ D,
  logLine false X c = logLine false Z c

theorem preserve {D : Finset Context} {X Z : Grid} (h : keeps D X Z) : records D X Z := by
  intro c hc
  unfold logLine flag ok
  rw [h c hc]

/-- Up to and including the third request there is always a response
agreeing on all old data. Both sides of the new response can use Z. -/
theorem survive {D : Finset Context} {X Y : Grid} (h : paired D X Y)
    (few : D.card ≤ 2) (c : Context) :
    ∃ Z, records D X Z ∧ paired (insert c D) Z Z := by
  obtain ⟨Z,old,pass⟩ := answer D X (check h).1 few c
  exact ⟨Z,preserve old,realize pass⟩

def rows : Finset Context := Finset.univ.image (fun i => (false,i))

theorem row_mem (i : Idx) : (false,i) ∈ rows :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩

/-- Choose a column based only on the three answers already received.
Even two freshly chosen distinct candidate histories cannot save it. -/
theorem break_after_rows (X Y : Grid) (h : paired rows X Y) :
    ∃ j : Idx, ∀ U V, records rows X U → ¬ paired (insert (true,j) rows) U V := by
  obtain ⟨j,bad⟩ := fourth X (fun i => (check h).1 _ (row_mem i))
  refine ⟨j,fun U V past here => ?_⟩
  exact bad U (fun i => congrArg Prod.fst (past _ (row_mem i)))
    ((check here).1 _ (Finset.mem_insert_self _ _))
end
end Commitment
