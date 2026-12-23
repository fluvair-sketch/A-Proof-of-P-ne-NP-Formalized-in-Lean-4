import FWSourceBit

/-! A finite set of legal keys forbids any extension by the same
    decoder. The archive has a separate update rule. Its last state
    can be stationary with a failed row and a twisted comparison. -/
namespace FinalWeave.SourceStop
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube (forcedSet)
open CoastlineQ.Own.Cube.Bundle (Record Process Trail Output)
open CoastlineQ.Own.Cube.Bundle.Trail (answer failure log)
open Feedback.Native (demand defend agrees)
open PNP.Replay (Slot)
open Pairs (Input)
open _root_.Weave.OddCube (Corner)
open SquareMask (Idx Cell)
open scoped Classical
noncomputable section
variable {p : Bits} {m : Cube.Machines} {q : Process m} {T : Finset Bits}
    {E n t j : ℕ} {F H R : Bits → Bits}

/-- No restriction at all on how the encoder reads a candidate.
    Only the output alphabet and the shared decoder are restricted. -/
theorem grid_exhausted (panel : SourcePanel.Real q p n T E)
    (encode : Bits → Cell E) (read : Cell E → Bits)
    (old : ∀ i : Idx E, read (encode (SourcePanel.code q p i)) =
      defend m.R.fn p (SourcePanel.code q p i)) :
    ∀ key, read key ≠ defend m.R.fn p (SourcePanel.lastCode q p n) := by
  let place := fun i : Idx E => encode (SourcePanel.code q p i)
  have law (i : Idx E) : read (place i)=SourcePanel.row q p i :=
    (old i).trans (panel.reported i)
  have inj : Function.Injective place := fun x y eq => panel.distinct
    ((law x).symm.trans ((congrArg read eq).trans (law y)))
  have onto := ((Fintype.bijective_iff_injective_and_card place).mpr
    ⟨inj, Fintype.card_congr (SquareMask.index E)⟩).2
  intro key
  obtain ⟨i,rfl⟩ := onto key
  exact fun same => panel.different m.R.fn m.check i (same.symm.trans (law i))

/-- In the cofinal construction the first failure after the grid
    still has a global single-fault certificate and a literal next reply. -/
theorem after_grid (out : Output m q p n T)
    (room : (2^E)^2+1≤(forcedSet p).card) (late : (forcedSet p).card<n) :
    let k := (2^E)^2
    let F := q.writer.fn
    let H := q.reader.fn
    k+1<n ∧ failure F H p k∉(log F H p k).tests ∧
    (∀ i : Idx E, failure F H p k≠SourcePanel.row q p i) ∧
    Cube.Fault p (answer F H p k) (failure F H p k) ∧
    agrees p (answer F H p (k+1)) (failure F H p k :: (log F H p k).tests) := by
  intro k F H
  have next : k+1<n := room.trans_lt late
  have old : k<n := (Nat.lt_succ_self k).trans next
  exact ⟨next,(out.final.rows _ old).2.2.1,
    fun i => Ne.symm (out.final.earlier i.isLt old),
    (out.phase _ old).2 room,LastStep.next_code out.final next⟩

theorem frozen_twist (a : Trail.Final F H p n T) (valid : p∈Shore.dom)
    (P : Pairs p j) (f : Slot E → Input j) (e : Corner ↪ Slot E)
    (source : Press.SourceTest R) (inj : Function.Injective f) :
    (∀ k, log F H p (n+k)=log F H p n) ∧
    ∀ c : Bits, c.length≤p.length^3 →
      (∃ z∈(log F H p n).tests, ¬demand p c z) ∧
      Press.twist P (R (Complexity.pair p c)) f e := by
  obtain ⟨_,halt,bad⟩ := Borrow.stops a
  constructor
  · intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.add_succ,Trail.log,ih]
      exact halt
  intro c fee
  obtain ⟨z,mem,fail⟩ := bad c fee
  have typed := (a.prefixAt n le_rfl).1.typed z mem
  exact ⟨⟨z,mem,fail⟩,(Press.same_candidate P f e source valid inj c).2.1.mpr
    (fun full => fail (full.2 z typed))⟩

end
end FinalWeave.SourceStop
#print axioms FinalWeave.SourceStop.grid_exhausted
#print axioms FinalWeave.SourceStop.after_grid
#print axioms FinalWeave.SourceStop.frozen_twist
