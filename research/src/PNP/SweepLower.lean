import PNP.SweepBase

/-! Lower a finite half-line controller to a numbered one-head table, one tick
per step. The permanent input label is the only source of the origin flag. -/

namespace PNP.Sweep

open Complexity PNP.ClockBridge
open PNP.TriangleSimulation (Word symbolAt orbit)

private theorem originFlag (w : Word) (i : ℕ) :
    decide (symbolAt w (i : ℤ) = 3) = decide (i = 0) := by
  change decide (symbolAt w (Int.ofNat i) = 3) = _
  cases i with
  | zero => rfl
  | succ j =>
    cases h : w[j]? with
    | none => simp [symbolAt, h]
    | some b => cases b <;> simp [symbolAt, h]

private def physicalDir (atOrigin : Bool) : Dir3 → Dir3
  | .left => if atOrigin then .stay else .left
  | .right => .right
  | .stay => .stay

private theorem physicalMove (i : ℕ) (d : Dir3) :
    OneHead.move i (physicalDir (decide (i = 0)) d) = (motion i d : ℤ) := by
  cases i <;> cases d <;> simp [physicalDir, OneHead.move, motion]

section
variable {Q A : Type} [Fintype Q] [Fintype A] (P : Controller Q A)

private noncomputable abbrev numbered : OneHead where
  states := Fintype.card Q
  symbols := Fintype.card A
  entry := Fintype.equivFin Q P.entry
  seed := fun s => Fintype.equivFin A (P.seed s)
  delta := fun q s a =>
    let z := decide (s = 3)
    let cmd := P.d ((Fintype.equivFin Q).symm q) z ((Fintype.equivFin A).symm a)
    (Fintype.equivFin Q cmd.1, Fintype.equivFin A cmd.2.1, physicalDir z cmd.2.2)
  result := fun q => P.result ((Fintype.equivFin Q).symm q)

private theorem numberedResult (q : Q) :
    (numbered P).result (Fintype.equivFin Q q) = P.result q :=
  congrArg P.result ((Fintype.equivFin Q).symm_apply_apply q)

/-- Only the nonnegative cells matter: the guarded head never leaves them. -/
private def Represents (w : Word) (x : Frame Q A) (c : (numbered P).Config) : Prop :=
  c.control = Fintype.equivFin Q x.q ∧ c.pos = (x.pos : ℤ) ∧
  c.label = symbolAt w ∧ ∀ i : ℕ, c.tape i = Fintype.equivFin A (x.mem i)

private theorem representsNext (w : Word) (x : Frame Q A) (c : (numbered P).Config)
    (hc : Represents P w x c) :
    Represents P w (advance P x) ((numbered P).next c) := by
  obtain ⟨hq, hp, hl, ht⟩ := hc
  cases h : P.result x.q with
  | some b =>
    have stop : (numbered P).result c.control = some b := by
      rw [hq, numberedResult, h]
    rw [(numbered P).stopped c stop, show advance P x = x by simp [advance, h]]
    exact ⟨hq, hp, hl, ht⟩
  | none =>
    let cmd := P.d x.q (decide (x.pos = 0)) (x.mem x.pos)
    have ha : (numbered P).action c =
        (Fintype.equivFin Q cmd.1, Fintype.equivFin A cmd.2.1,
          physicalDir (decide (x.pos = 0)) cmd.2.2) := by
      unfold OneHead.action
      rw [hq, hp, hl, ht x.pos]
      simp only [OneHead.tick, numbered, Equiv.symm_apply_apply, h, originFlag, cmd]
    have hx : advance P x =
        ⟨cmd.1, motion x.pos cmd.2.2, Function.update x.mem x.pos cmd.2.1⟩ := by
      simp only [advance, h, cmd]
    rw [hx]
    unfold Represents OneHead.next
    rw [ha, hp]
    refine ⟨rfl, physicalMove x.pos cmd.2.2, hl, ?_⟩
    intro i
    change (if (i : ℤ) = (x.pos : ℤ) then Fintype.equivFin A cmd.2.1 else c.tape i) =
      Fintype.equivFin A (Function.update x.mem x.pos cmd.2.1 i)
    by_cases hi : i = x.pos
    · subst i
      simp
    · have hne : (i : ℤ) ≠ (x.pos : ℤ) := by omega
      rw [ite_eq_right hne, Function.update_of_ne hi, ht i]

private theorem representsOrbit (w : Word) (x : Frame Q A) (c : (numbered P).Config)
    (hc : Represents P w x c) (n : ℕ) :
    Represents P w (orbit (advance P) n x) (orbit (numbered P).next n c) := by
  induction n generalizing x c with
  | zero => exact hc
  | succ n ih => exact ih _ _ (representsNext P w x c hc)

end

/-- One fixed physical table preserves the time and result of every return
of the controller to the origin in a terminal state. -/
theorem lower {Q A : Type} [Fintype Q] [Fintype A] (P : Controller Q A) :
    ∃ L : PNP.ClockBridge.OneHead, ∀ (w : Word) (n : ℕ) (b : Bool),
      (orbit (advance P) n (initial P w)).pos = 0 →
      P.result (orbit (advance P) n (initial P w)).q = some b →
      (orbit L.next n (L.start w)).pos = 0 ∧
      L.result (orbit L.next n (L.start w)).control = some b := by
  refine ⟨numbered P, ?_⟩
  intro w n b hpos hres
  have start : Represents P w (initial P w) ((numbered P).start w) :=
    ⟨rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨hq, hp, _, _⟩ := representsOrbit P w _ _ start n
  constructor
  · exact hp.trans (congrArg (fun i : ℕ => (i : ℤ)) hpos)
  · rw [hq, numberedResult, hres]

end PNP.Sweep
