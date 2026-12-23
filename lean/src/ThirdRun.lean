import Complexitylib.Models.TuringMachine
import Mathlib.Logic.Function.Iterate

/-! Exact ticks on the library's read-only-input TM. Only the
post-halt padding is artificial. Local equality keeps the entire
writable configuration and head position, not the unscanned input. -/
namespace Elevator.Third
open Complexity
abbrev Bits := List Bool

variable {n t : ℕ}
abbrev Local (n : ℕ) (Q : Type) := Q × ℕ × (Fin n → Tape) × Tape
def localPart {Q : Type} (c : Cfg n Q) : Local n Q := (c.state,c.input.head,c.work,c.output)
def tick (M : TM n) (c : Cfg n M.Q) := (M.step c).getD c
def run (M : TM n) (x : Bits) (t : ℕ) := (tick M)^[t] (M.initCfg x)
def pos (M : TM n) (x : Bits) (t : ℕ) := (run M x t).input.head
def tape (x : Bits) (p : ℕ) := (Tape.init (x.map Γ.ofBool)).cells p
def read (M : TM n) (x : Bits) (t : ℕ) := (run M x t).input.read
def samePast (M : TM n) (x y : Bits) (t : ℕ) := ∀ i<t, read M x i=read M y i
def Verdict (M : TM n) (x : Bits) (b : Bool) :=
  ∃ t, M.halted (run M x t) ∧ (run M x t).output.cells 1=Γ.ofBool b

variable (M : TM n) (x : Bits)
theorem next (t : ℕ) : run M x (t+1)=tick M (run M x t) := by
  rw [run,Function.iterate_succ_apply'];rfl

theorem input (t : ℕ) : (run M x t).input.cells=tape x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [next,tick,TM.step]
    split
    · exact ih
    · exact (Tape.move_cells _ _).trans ih

theorem read_at (t : ℕ) : read M x t=tape x (pos M x t) := by
  rw [read,Tape.read,input];rfl

theorem head_step (t : ℕ) : pos M x (t+1)≤pos M x t+1 := by
  unfold pos
  rw [next,tick,TM.step]
  split
  · exact Nat.le_succ _
  · exact Tape.head_move_le _ _

theorem speed (t : ℕ) : pos M x t≤t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (head_step M x t).trans (Nat.succ_le_succ ih)

theorem stopped {c : Cfg n M.Q} (h : M.halted c) : tick M c=c := by
  rw [tick,TM.step,ite_eq_left h];rfl

theorem after {t u : ℕ} (l : t≤u) (h : M.halted (run M x t)) :
    run M x u=run M x t := by
  induction u, l using Nat.le_induction with
  | base => rfl
  | succ u _ ih => rw [next,ih,stopped M h]

theorem sim {a b : Cfg n M.Q} (p : M.reachesIn t a b) : (tick M)^[t] a=b := by
  induction p with
  | zero => rfl
  | step step _ ih =>
    rw [Function.iterate_succ_apply,tick,step]
    exact ih

theorem real (t : ℕ) :
    ∃ s≤t, M.reachesIn s (M.initCfg x) (run M x t) ∧ (s=t ∨ M.halted (run M x t)) := by
  induction t with
  | zero => exact ⟨0,le_rfl,.zero,.inl rfl⟩
  | succ t ih =>
    obtain ⟨s,l,path,e⟩ := ih
    by_cases h : M.halted (run M x t)
    · rw [next,stopped M h]
      exact ⟨s,l.trans (Nat.le_succ _),path,.inr h⟩
    · have st := e.resolve_right h
      subst s
      have step : M.step (run M x t)=some (run M x (t+1)) := by
        rw [next,tick,TM.step,ite_eq_right h];rfl
      exact ⟨t+1,le_rfl,TM.reachesIn_snoc path step,.inl rfl⟩

theorem on_time (t : ℕ) (go : ¬M.halted (run M x t)) :
    M.reachesIn t (M.initCfg x) (run M x t) ∧
    M.step (run M x t)=some (run M x (t+1)) ∧
    M.reachesIn (t+1) (M.initCfg x) (run M x (t+1)) := by
  obtain ⟨s,_,p,a⟩ := real M x t
  have q := a.resolve_right go
  subst s
  have e : M.step (run M x t)=some (run M x (t+1)) := by
    rw [next,tick,TM.step,ite_eq_right go];rfl
  exact ⟨p,e,TM.reachesIn_snoc p e⟩

theorem local_step {a b : Cfg n M.Q} (h : localPart a=localPart b)
    (same : a.input.read=b.input.read) : localPart (tick M a)=localPart (tick M b) := by
  obtain ⟨q,p,u,v⟩ := a
  obtain ⟨q',p',u',v'⟩ := b
  simp only [localPart,Prod.mk.injEq] at h
  obtain ⟨rfl,head,rfl,rfl⟩ := h
  change p.read=p'.read at same
  simp only [tick,TM.step,same]
  split
  · exact Prod.ext rfl (Prod.ext head rfl)
  · have movement (d : Dir3) : (p.move d).head=(p'.move d).head := by
      cases d <;> simp only [Tape.move,head]
    exact Prod.ext rfl (Prod.ext (movement _) rfl)

variable {x y : Bits}
theorem local_eq (e : samePast M x y t) :
    localPart (run M x t)=localPart (run M y t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [next,next]
    exact local_step M (ih (fun i l => e i (by omega))) (e t (Nat.lt_succ_self t))

theorem pos_eq (e : samePast M x y t) : pos M x t=pos M y t :=
  congrArg (fun a => a.2.1) (local_eq M e)

theorem before {s : ℕ} (e : samePast M x y t) (le : s≤t) : samePast M x y s :=
  fun i l => e i (l.trans_le le)

theorem remember {i j : ℕ} (lt : i<j) (d : read M x i≠read M y i) :
    ¬samePast M x y j := fun p => d (p i lt)

end Elevator.Third
#print axioms Elevator.Third.on_time
#print axioms Elevator.Third.local_eq
#print axioms Elevator.Third.remember
