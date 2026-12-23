import NativeRecurrence

/-! # The repair bit extracted from an equal-length actual fork

Hold the formula, its original public prefix and the checked archive
fixed. The changing internal cursor is the five X cells before X12.
At this position the row equation forces the next literal in every
accepted continuation. No input length or interchange of 0/1 is used.
-/
namespace CheckedCursor
open TwinSheet Geometry TwoCopies JointMove FourStroke
open scoped Classical
noncomputable section

abbrev Archive := Set Pairing

def cursor (P : Pairing) := (P.X 0 0,P.X 0 1,P.X 0 2,P.X 1 0,P.X 1 1)

def slot (P : Pairing) := P.X 1 2

def report (H : Archive) (P : Pairing) :=
  decide (∃ Q ∈ H, cursor Q=cursor P ∧ slot Q=false)

def holds (H : Archive) (P : Pairing) := P ∈ H ∧ mate P ∈ H

theorem row (P : Pairing) : slot P = (P.X 1 0 ^^ P.X 1 1) := by
  have ok : ((P.X 1 0 ^^ P.X 1 1) ^^ P.X 1 2)=false := P.rows 1
  exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ c)=false → c=(a ^^ b)) _ _ _ ok

theorem unanimous {P Q : Pairing} (e : cursor P=cursor Q) : slot P=slot Q := by
  have f : (P.X 1 0,P.X 1 1)=(Q.X 1 0,Q.X 1 1) := congrArg (fun z => z.2.2.2) e
  rw [row,row];exact congrArg (fun z => z.1 ^^ z.2) f

theorem actual {H : Archive} {P : Pairing} (mem : P ∈ H) : report H P = !slot P := by
  apply Bool.eq_iff_iff.mpr
  rw [report,decide_eq_true_iff,Bool.not_eq_true']
  constructor
  · rintro ⟨Q,_,e,v⟩;exact (unanimous e).symm.trans v
  · intro h;exact ⟨P,mem,rfl,h⟩

theorem safe {H : Archive} {P : Pairing} (mem : P ∈ H) :
    let deleted := if report H P then true else false
    ∀ Q, cursor Q=cursor P → slot Q ≠ deleted := by
  intro deleted Q eq
  rw [unanimous eq]
  dsimp [deleted];rw [actual mem];cases slot P <;> decide

theorem read_mate (P : Pairing) : slot (mate P) = !slot P := by
  change (P.X 1 2 ^^ true) = !(P.X 1 2)
  simp

theorem changed (P : Pairing) : cursor (mate P) ≠ cursor P := by
  intro e;have impossible := unanimous e
  rw [read_mate] at impossible;cases k : slot P <;> simp [k] at impossible

theorem rechecked {H : Archive} {P : Pairing} (h : holds H P) :
    report H (mate P) = !(report H P) := by rw [actual h.2,actual h.1,read_mate]

/-- Use the actual four old contacts; there is no direct write to report. -/
def drive (P : Pairing) (b : Bool) := walk P (if b then block center else flat center)

theorem moves {P : Pairing} (on : showAt P center=true) (b : Bool) :
    drive P b = if b then mate P else P := by
  cases b
  · exact FourStroke.flat_id _ _
  · exact (MemoryBit.opposite on).1

theorem display {P : Pairing} (on : showAt P center=true) (b : Bool) :
    view (drive P b)=view P := by
  rw [moves on];split
  · exact snapshot _
  · rfl

theorem ready {P : Pairing} (on : showAt P center=true) (b : Bool) :
    showAt (drive P b) center=true := (all_old _ _ _).trans on

theorem covered {H : Archive} {P : Pairing} (h : holds H P) (on : showAt P center=true) (b : Bool) :
    holds H (drive P b) := by
  rw [moves on];split
  · exact ⟨h.2,(TwoCopies.twice P).symm ▸ h.1⟩
  · exact h

theorem signal {H : Archive} {P : Pairing} (h : holds H P) (on : showAt P center=true) (b : Bool) :
    report H (drive P b) = (report H P ^^ b) := by
  rw [moves on];cases b <;> simp [rechecked h]

theorem combine {P : Pairing} (on : showAt P center=true) (b c : Bool) :
    drive (drive P b) c = drive P (b ^^ c) := by
  rw [moves (ready on b),moves on,moves on]
  cases b <;> cases c <;> simp [TwoCopies.twice]

theorem manual (P : Pairing) (b : Bool) : drive (drive P b) b = P := by
  cases b
  · simp [drive,FourStroke.flat_id]
  · exact FourStroke.involution _ _
end
end CheckedCursor
