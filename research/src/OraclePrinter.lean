import RelativeMachines
import Mathlib.Tactic.DeriveFintype

/-! Compile any ordinary deterministic polynomial-time preprocessor
to a Boolean-oracle machine. The machine first uses its query tape
as the preprocessor's unrestricted output tape, then returns to the
left marker, scans to the first blank, and performs a single lookup.
No ordinary work head is used as an uncharged register. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open Relative (W fast)
open scoped Classical
noncomputable section

inductive Phase (Q : Type) where
  | run (q : Q)
  | wind
  | scan
  | ask
  | send (b : Bool)
  | done
  deriving DecidableEq, Fintype

variable {n : ℕ} (M : TM n)
abbrev Transition (M : TM n) := OracleLocalTransition n (Phase M.Q)

def keep : Γ → Γw
  | .one => .one
  | .zero => .zero
  | _ => .blank

def safe (b : Γ) := if b=Γ.start then Dir3.right else Dir3.stay
def branch {Q : Type} : Phase Q → Option (Phase Q × Phase Q)
  | .ask => some (.send true,.send false)
  | _ => none

def advanceEnd (q : Phase M.Q) (a b : Γ) (d : Dir3) (v : Γw := .blank) : Transition M :=
  { nextState:=q, queryWrite:=keep a, queryDir:=if a=Γ.start then .right else d
    inputDir:= Dir3.right, workDirs:=fun _ => .right, workWrites:=fun _ => .blank
    outputWrite:=v, outputDir:=safe b }

def rewind (a b : Γ) : Transition M :=
  advanceEnd M (if a=Γ.start then .scan else .wind) a b .left

def forward (a b : Γ) : Transition M :=
  if a=Γ.blank then advanceEnd M .ask a b .stay
  else advanceEnd M .scan a b .right

def instruction (q : Phase M.Q) (u a : Γ) (w : Fin n → Γ) (b : Γ) : Transition M :=
  match q with
  | .run k =>
    if k=M.qhalt then rewind M a b
    else
      let (k',ws,out,input,ds,move) := M.δ k u w a
      { nextState:= .run k', inputDir:=input, workDirs:=ds, workWrites:=ws
        queryWrite:=out, queryDir:=move, outputWrite:=.blank, outputDir:=safe b }
  | .wind => rewind M a b
  | .scan => forward M a b
  | .send d => advanceEnd M .done a b .right (.ofBool d)
  | _ => advanceEnd M .done a b .right

def printer : OracleTM n where
  Q := Phase M.Q
  qstart := .run M.qstart
  qhalt := .done
  queryTransition := branch
  localTransition := instruction M
  localTransition_right_of_start := by
    intro q u a w b
    have ok (s d v) :
        let t := advanceEnd M s a b d v
        (u=Γ.start → t.inputDir= Dir3.right) ∧ (a=Γ.start → t.queryDir= Dir3.right) ∧
        (∀ i, w i=Γ.start → t.workDirs i= Dir3.right) ∧ (b=Γ.start → t.outputDir= Dir3.right) := by
      simp [advanceEnd,safe]
      tauto
    cases q with
    | run k =>
      rw [instruction]
      split
      · exact ok _ _ _
      have h := M.δ_right_of_start k u w a
      generalize g : M.δ k u w a=z at *
      obtain ⟨q0,w0,a0,d0,v0,r0⟩ := z
      exact ⟨h.1,h.2.2,h.2.1,fun e => by simp [safe,e]⟩
    | scan => rw [instruction,forward];split <;> exact ok _ _ _
    | _ => exact ok _ _ _

def bank := (Tape.init []).move .right
def free (t : Tape) := t=Tape.init [] ∨ t=bank

theorem wait (t : Tape) (h : free t) :
    t.writeAndMove Γ.blank (safe t.read)=bank := by
  rcases h with rfl|rfl
  · rfl
  change ((bank.write Γ.blank).move .stay)=bank
  change bank.write Γ.blank=bank
  have ne : bank.head≠0 := by decide
  rw [Tape.write,ite_eq_right ne]
  have e : Function.update bank.cells bank.head Γ.blank=bank.cells :=
    Function.update_eq_self _ _
  rw [e]

def simulated (x : Cfg n M.Q) (o : Tape) : OracleCfg n (printer M).Q :=
  ⟨Phase.run x.state,x.input,x.output,x.work,o⟩

theorem simulate_step {x y : Cfg n M.Q} {o : Tape} (h : M.step x=some y) (v : free o)
    (A : BooleanOracle) :
    (printer M).step A (simulated M x o)=some (simulated M y bank) := by
  have k := TM.state_ne_qhalt_of_step h
  rw [TM.step,ite_eq_right k] at h
  generalize d : M.δ x.state x.input.read (fun i => (x.work i).read) x.output.read=z at h
  obtain ⟨s,w,r,u,i,j⟩ := z
  cases h
  simp only [OracleTM.step,printer,simulated,branch,reduceCtorEq,
    ite_false,instruction,ite_eq_right k,d,Γw.toΓ,wait o v]

theorem simulate {x y : Cfg n M.Q} {t : ℕ} (h : M.reachesIn t x y)
    (A : BooleanOracle) {o : Tape} (v : free o) :
    ∃ r, free r ∧ (printer M).reachesIn A t (simulated M x o) (simulated M y r) := by
  induction h generalizing o with
  | zero => exact ⟨_,v,.zero⟩
  | step s _ ih =>
    obtain ⟨r,c,w⟩ := ih (o:=bank) (.inr rfl)
    exact ⟨_,c,.step (simulate_step M s v A) w⟩

end
end KnotRoundTrip.Next.OracleControl
