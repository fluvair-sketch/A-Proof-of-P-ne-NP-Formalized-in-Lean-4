import CoastLocal
import CoastReal

/-! Independent cell conditions once time and *all* of the
metadata are fixed. In this class the two target slots and the
two mandatory head slots are enough for all counterfactual
KEEP checks. A reader of these conditions still has to be paid. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode
open scoped Classical
noncomputable section
variable {k t j w d B T : ℕ} {raw : TMDesc}

variable {tm : TM 1}
structure Frame (tm : TM 1) where
  state : ℕ → Meta tm.Q → Prop
  cell : ℕ → Meta tm.Q → Writable → Γ → Prop

def Frame.rel (F : Frame tm) : LocalInv 2 tm.Q :=
  fun t m a v => F.state t m ∧ ∀ i, F.cell t m (a i) (v i)

structure Valid (c : Cfg 1 tm.Q) (d : ℕ) (F : Frame tm) : Prop where
  init : F.state 0 (viewMeta c)
  first : ∀ a, F.cell 0 (viewMeta c) a (viewCell c a)
  safe : ∀ t≤d, ∀ m, F.state t m → m.state=tm.qhalt → ¬F.cell t m (.out 1) Γ.one
  step : ∀ t<d, ∀ m, F.state t m → m.state≠tm.qhalt → ∀ wr wo,
    F.cell t m (.work m.workHead) wr → F.cell t m (.out m.outHead) wo →
    let m' := nextMeta tm c.input.cells m wr wo
    F.state (t+1) m' ∧ ∀ a s, F.cell t m a s →
      F.cell (t+1) m' a (nextCell tm c.input.cells m wr wo a s)

def heads (i : Fin 2) : Fin 2 ⊕ Bool := .inr (decide (i.val=1))
theorem ordered : StrictMono (fun i => rowIndex (heads i)) := by
  intro i j p
  fin_cases i <;> fin_cases j <;> simp [heads,rowIndex] at p ⊢
theorem unique {Q : Type} (m : Meta Q) (a : Addr) :
    Function.Injective (fun i => extendAddr m a (heads i)) := by
  intro i j h;fin_cases i <;> fin_cases j <;> first | rfl | contradiction

variable {c : Cfg 1 tm.Q} {F : Frame tm}
theorem local_step (v : Valid c d F) : LocalAdvance tm c.input.cells d F.rel := by
  intro t l m a p nh i _ old
  obtain ⟨h,u⟩ := old Sum.inl (fun _ _ k => k) i
  have r := (old heads ordered (unique m a)).2
  have k := v.step t l m h nh (p (.inr false)) (p (.inr true)) (r 0) (r 1)
  exact ⟨k.1,fun j => k.2 _ _ (u j)⟩
theorem local_forbid (v : Valid c d F) : RejectsHaltOne tm d F.rel := by
  rintro t l m h a p _ ⟨j,q,w⟩ ⟨k,f⟩
  have r := f j;rw [q,w] at r;exact v.safe _ l m k h r

theorem real_guard {c : Cfg 1 raw.toTM.Q} {G : Frame raw.toTM}
    (v : Valid c d G) (a : metaAtMost B (viewMeta c)) (e : B+d<2^w)
    {C : RawCircuit} (paid : ∀ t m u r, NativeFits w t m u →
      (invariantOfCode (k:=2) raw w C t m u r=true ↔ metaAtMost (B+t) m ∧ G.rel t m u r))
    (state : ℕ → Option raw.toTM.Q) (row : Bits) :
    clears raw w d c state C row :=
  anyLocalGuard_all_original_rows _ _ _ _ _ _ _ G.rel a e
    (fun _ => ⟨v.init,fun _ => v.first _⟩) (local_step v) (local_forbid v) paid row
end
end KnotRoundTrip.Next.Coast.Native
