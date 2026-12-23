import ShoreFields

/-! Equality of the actual unabridged bit tests. Aliased payloads,
invalid states and off-length words use their original semantics. -/
namespace KnotRoundTrip.Next.Shore
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {D : TMDesc} {k t w j : ℕ}

theorem trial (D : TMDesc) (c : Cfg 1 D.toTM.Q) (d w : ℕ) (C : RawCircuit)
    (r : Trial 2 D.toTM.Q) :
    testTrial D.toTM c d (invariantOfCode D w C) r =
    Coast.Native.testTrial D.toTM c d (Coast.Native.invariantOfCode D w C) (moveTrial r) := by
  cases r with
  | initial a =>
    have v : (fun i => viewCell c (a i)) =
        (fun i => Coast.Native.viewCell c ((address ∘ a) i)) := funext fun _ => cell _ _
    rw [moveTrial,testTrial,Coast.Native.testTrial,distinct,value,v];rfl
  | forbid t m a v =>
    rw [moveTrial,testTrial,Coast.Native.testTrial,distinct,danger,value];rfl
  | closure t m a v =>
    have u : (fun i => nextCell D.toTM c.input.cells m (v (.inr false)) (v (.inr true))
        (a i) (v (.inl i))) =
        (fun i => Coast.Native.nextCell D.toTM c.input.cells (metadata m) (v (.inr false))
          (v (.inr true)) ((address ∘ a) i) (v (.inl i))) :=
      funext fun _ => update _ _ _ _ _ _ _
    simp only [moveTrial,testTrial,Coast.Native.testTrial]
    rw [distinct,agrees,keep,value,u]
    rfl

theorem slots (w : ℕ) (row : Bits) :
    (address ∘ (initialAddr (k:=2) w row))=Coast.Native.initialAddr (k:=2) w row := by
  funext i;rw [Function.comp_apply,initialAddr,Coast.Native.initialAddr]
  split <;> rfl

theorem decode (D : TMDesc) (w : ℕ) (row : Bits) :
    (decodeTrialBits (k:=2) w (nativeTrialDecodeState D) row).map moveTrial =
    Coast.Native.decodeTrialBits (k:=2) w (Coast.Native.nativeTrialDecodeState D) row := by
  have e : readNatField = Coast.Native.readNatField := rfl
  have a := slots w row
  unfold initialAddr Coast.Native.initialAddr at a
  dsimp only at a
  have d : nativeTrialDecodeState D = Coast.Native.nativeTrialDecodeState D := rfl
  unfold decodeTrialBits Coast.Native.decodeTrialBits
  rw [show trialBitLength 2 w=Coast.Native.trialBitLength 2 w from rfl]
  split
  · rfl
  dsimp only
  rw [d]
  simp only [e] at a ⊢
  cases t : Coast.Native.readNatField row 0 2 with
  | zero =>
    simp only [Option.map,moveTrial,a]
  | succ j =>
    cases j with
    | zero =>
      cases h : Coast.Native.nativeTrialDecodeState D (Coast.Native.readNatField row (2+w) w)
      · rfl
      simp only [h,Option.bind,Bind.bind,Option.map,moveTrial,a]
      rfl
    | succ j =>
      cases j with
      | zero =>
        cases h : Coast.Native.nativeTrialDecodeState D (Coast.Native.readNatField row (2+w) w)
        · rfl
        simp only [h,Option.bind,Bind.bind,Option.map,moveTrial,a]
        rfl
      | succ j => rfl

theorem core (D : TMDesc) (c : Cfg 1 D.toTM.Q) (w d : ℕ) (C : RawCircuit) (row : Bits) :
    testTrialBits D.toTM c d w (nativeTrialDecodeState D)
      (invariantOfCode (k:=2) D w C) row =
    Coast.Native.testTrialBits D.toTM c d w (Coast.Native.nativeTrialDecodeState D)
      (Coast.Native.invariantOfCode (k:=2) D w C) row := by
  rw [testTrialBits,Coast.Native.testTrialBits,←decode]
  cases decodeTrialBits (k:=2) w (nativeTrialDecodeState D) row with
  | none => rfl
  | some r => exact trial _ _ _ _ _ r
end
end KnotRoundTrip.Next.Shore
