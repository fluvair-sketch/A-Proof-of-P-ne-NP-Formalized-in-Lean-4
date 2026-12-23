import PaperPanel

/-! The previously visible bit b enters exactly through b AND Sat(F)
on this family. All four addresses are admitted. Different addresses
and different source formulas may have exactly the same public image. -/
namespace Elevator.Paper.Panel
open Complexity Complexity.SAT Middle BarrierRoundTrip
open scoped Classical
noncomputable section

def active (b : Bool) (φ : CNF) : Bool := decide (b=true ∧ φ.Satisfiable)
def image (b : Bool) (φ : CNF) (a t : W) := joint (pack (Screen.board b φ) a t)
def signal (w : W) := allow (state w) true
def accepts : Language := {w | ¬signal w=true}

variable {a a' : W}
theorem projection (b : Bool) (φ : CNF) (len : a.length=2) :
    gate (pair (Screen.board b φ) a)=(true,active b φ) := by
  obtain ⟨v,g,_,_⟩ := Screen.table b φ len
  apply Prod.ext
  · simp only [gate,pairFst_pair,pairSnd_pair,decide_eq_true_eq,v]
  · apply Bool.eq_iff_iff.mpr
    simp only [gate,active,decide_eq_true_eq,Circuit.mixed,Set.mem_ofPred_eq,pairFst_pair,
      pairSnd_pair,and_iff_right v,g]

theorem entire (b : Bool) (φ : CNF) (len : a.length=2) (t : W) :
    image b φ a t=normal (board (true,active b φ) t) := by
  rw [image,sealed,projection _ _ len]

theorem read (b : Bool) (φ : CNF) (len : a.length=2) (t : W) :
    state (image b φ a t)=(true,active b φ) := by
  rw [image,readout,pack,pairFst_pair,projection _ _ len]

theorem joint_eq (b c : Bool) (φ ψ : CNF) (len : a.length=2) (len' : a'.length=2) (t : W) :
    image b φ a t=image c ψ a' t ↔ (b=true ∧ φ.Satisfiable ↔ c=true ∧ ψ.Satisfiable) := by
  constructor
  · intro h
    have p := congrArg state h
    rw [read _ _ len,read _ _ len'] at p
    have same : active b φ=active c ψ := congrArg Prod.snd p
    have e := Bool.eq_iff_iff.mp same
    simpa only [active,decide_eq_true_eq] using e
  · intro h
    have same : active b φ=active c ψ := decide_eq_decide.mpr h
    rw [entire _ _ len,entire _ _ len',same]

theorem collapse_pair (φ : CNF) (len : a.length=2) (len' : a'.length=2) (t : W) :
    image false φ a t=image true φ a' t ↔ ¬φ.Satisfiable := by
  rw [joint_eq _ _ _ _ len len'];simp

theorem no_trace {φ : CNF} (no : ¬φ.Satisfiable) (len : a.length=2)
    (len' : a'.length=2) (t : W) {X : Type} (post : W → X) :
    post (image false φ a t)=post (image true φ a' t) :=
  congrArg post ((collapse_pair φ len len' t).mpr no)

theorem retained (b : Bool) (φ : CNF) (len : a.length=2) (t : W) :
    signal (image b φ a t)=active b φ := by rw [signal,read _ _ len];rfl

theorem known_flag {φ : CNF} (sat : φ.Satisfiable) (b : Bool) (len : a.length=2) (t : W) :
    signal (image b φ a t)=b := by
  simp [retained _ _ len,active,sat]

theorem public_test : accepts∈P := FPPred.mem_P (flag_fp true).not

theorem same_task (b : Bool) (φ : CNF) (len : a.length=2) (t : W) :
    (image b φ a t∈accepts ↔ Screen.board b φ∈Circuit.closed) ∧
    (∀ u : W, u.length=2 →
      (image b φ a t∈accepts ↔ Circuit.completeAt (Screen.board b φ) u)) := by
  have p : image b φ a t∈accepts ↔ ¬(b=true ∧ φ.Satisfiable) := by
    simp only [accepts,Set.mem_ofPred_eq,retained _ _ len,active,decide_eq_true_eq]
  exact ⟨p.trans (Screen.language b φ).symm,
    fun u h => p.trans (Screen.table _ _ h).2.2.1.symm⟩

end
end Elevator.Paper.Panel
#print axioms Elevator.Paper.Panel.joint_eq
#print axioms Elevator.Paper.Panel.collapse_pair
#print axioms Elevator.Paper.Panel.no_trace
#print axioms Elevator.Paper.Panel.same_task
