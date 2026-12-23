import LivePairs
import OneDirection

/-!
# One generalized orthogonal direction, not a separate direction per level

This is an algebraic dual of the space of all Boolean functions. Its action
is ultrafilter evaluation, not a finite gate, a finite support vector, or an
admissible arithmetic ledger by itself.
-/
namespace UniversalDirection
open LivePairs PNP Filter
abbrev F := ZMod 2
abbrev Dual := (Query → F) →ₗ[F] F

noncomputable def truth (q : Query) : F := by
  classical
  exact if yes q then 1 else 0

def answer (r : Transfer.Reader) (q : Query) : F :=
  if r.answers q.1 q.2 then 1 else 0

def Sees (f : Query → F) : Prop :=
  ∃ k, ∃ table : List ℕ → F, ∀ q, f q = table (view k q)

def gap (L : Dual) : Prop := L truth = 1 ∧ ∀ f, Sees f → L f = 0

theorem sees (r : Transfer.Reader) : Sees (answer r) :=
  ⟨r.level,fun t => if r.decode t then 1 else 0,fun _ => rfl⟩

theorem correct {r : Transfer.Reader} (hr : Transfer.Correct r) : answer r = truth := by
  classical
  funext q
  unfold answer truth yes
  by_cases live : PrefixLanguage.Live q.1 q.2
  · rw [ite_eq_left live,ite_eq_left ((hr _ _).mpr live)]
  · rw [ite_eq_right live,ite_eq_right (fun y => live ((hr _ _).mp y))]

theorem direction_of_pair {U : Ultrafilter Pair} (h : Paired U) : gap (OneDirection.delta U) := by
  constructor
  · apply OneDirection.value
    apply h.split.mono
    intro p hp
    simp only [truth,ite_eq_left hp.1,ite_eq_right hp.2,sub_zero]
  · rintro f ⟨k,table,ok⟩
    apply OneDirection.kills
    exact (h.fixed k).mono fun p e => (ok p.1).trans ((congrArg table e).trans (ok p.2).symm)

open scoped Classical in
/-- This direction genuinely kills every ordinary polynomial-time test
on the encoded query, not just every member of a small selected family. -/
theorem kills_P {L : Dual} (h : gap L) (T : Complexity.P) :
    L (fun q => if decide (Complexity.pair q.1 q.2 ∈ T.val) then 1 else 0) = 0 := by
  classical
  obtain ⟨k,d,answerT⟩ := ClockBridge.captured_of_mem_P_of_sweep ClockBridge.markedSweep T.property
  apply h.2
  refine ⟨k, fun t => if d t then 1 else 0, fun q => ?_⟩
  exact congrArg (fun b : Bool => if b then (1:F) else 0) (answerT (Complexity.pair q.1 q.2)).symm

/-- A single direction works for every entire decoder table and hence on
its pointwise error. This does not assert a common finite error location. -/
theorem errors {L : Dual} (h : gap L) (r : Transfer.Reader) : L (truth - answer r) = 1 := by
  rw [map_sub,h.1,h.2 _ (sees r),sub_zero]

theorem one_direction : ArithmeticTransfer.SourceTransfer ↔ ∃ L : Dual, gap L := by
  constructor
  · intro src
    obtain ⟨U,h⟩ := one_coupling.mp src
    exact ⟨_,direction_of_pair h⟩
  · rintro ⟨L,h⟩
    apply ArithmeticTransfer.source_iff_no_supply.mpr
    rintro ⟨s⟩
    have b := h.2 _ (sees s.reader)
    rw [correct s.correct,h.1] at b
    exact one_ne_zero b
end UniversalDirection
