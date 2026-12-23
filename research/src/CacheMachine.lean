import Complexitylib.Models.TuringMachine.Combinators.RetargetCompute
import Complexitylib.Models.TuringMachine.Tape.Encoding
import Complexitylib.Models.TuringMachine.Internal
import Mathlib.Data.Fintype.Sum

/-! A full one-pass copy on the physical machine. Only the head
of the added work tape rewinds. The original input head stays on
the first blank thereafter. The source may revisit the saved data
in any order. No output tape or state is used as a free store. -/
namespace KnotRoundTrip.Next.Cache
open Complexity
open scoped Classical
noncomputable section
abbrev W := List Bool
variable {k : ℕ} (M : TM k)

open TM (idleDir readBackWrite retargetInputStarted)
abbrev Q := Bool ⊕ M.Q
abbrev Action := Q M × (Fin (k+1) → Γw) × Γw × Dir3 × (Fin (k+1) → Dir3) × Dir3
def load (i : Γ) (w : Fin (k+1) → Γ) (o : Γ) : Action M :=
  (.inl false,fun j => if j.val<k then .blank else readBackWrite i,
    .blank,.right,fun j => if j.val<k then idleDir (w j) else .right,idleDir o)
def turn (i : Γ) (w : Fin (k+1) → Γ) (o : Γ) : Action M :=
  (if w (Fin.last k)=Γ.start then .inr (retargetInputStarted M).qstart else .inl true,
    fun j => readBackWrite (w j),.blank,idleDir i,
    fun j => if j.val<k then idleDir (w j) else TM.moveLeftDir (w j),idleDir o)
def act (q : Q M) (i : Γ) (w : Fin (k+1) → Γ) (o : Γ) : Action M :=
  match q with
  | .inl b => if b=false ∧ i≠Γ.blank then load M i w o else turn M i w o
  | .inr a =>
    let g := (retargetInputStarted M).δ a i w o
    (.inr g.1,g.2)

abbrev machine : TM (k+1) where
  Q := Q M
  qstart := .inl false
  qhalt := .inr M.qhalt
  δ := act M
  δ_right_of_start := by
    intro q i w o
    cases q with
    | inr a => exact (retargetInputStarted M).δ_right_of_start a i w o
    | inl b =>
      by_cases e : b=false ∧ i≠Γ.blank
      · simp only [act,ite_eq_left e,load]
        refine ⟨fun _ => trivial,fun j h => ?_,TM.idleDir_right_of_start⟩
        split
        · exact TM.idleDir_right_of_start h
        rfl
      simp only [act,ite_eq_right e,turn]
      refine ⟨TM.idleDir_right_of_start,fun j h => ?_,TM.idleDir_right_of_start⟩
      split
      · exact TM.idleDir_right_of_start h
      exact TM.moveLeftDir_right_of_start h

abbrev State := Cfg (k+1) (Q M)
abbrev VM := Cfg (k+1) M.Q
def embed (c : VM M) : State M := ⟨.inr c.state,c.input,c.work,c.output⟩

theorem step {c d : VM M} (p : (retargetInputStarted M).step c=some d) :
    (machine M).step (embed M c)=some (embed M d) := by
  have e : (machine M).step (embed M c)=((retargetInputStarted M).step c).map (embed M) := by
    simp only [TM.step,machine,embed,act,Sum.inr.injEq,TM.retargetInputStarted,TM.retargetInput]
    split <;> rfl
  rw [e,p];rfl
theorem lift {c d : Cfg (k+1) (retargetInputStarted M).Q} {t : ℕ} (h : (retargetInputStarted M).reachesIn t c d) :
    (machine M).reachesIn t (embed M c) (embed M d) := by
  induction h with
  | zero => exact .zero
  | step p _ ih => exact .step (step M p) ih
end
end KnotRoundTrip.Next.Cache
