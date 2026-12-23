import Complexitylib.Models.TuringMachine.Oracle
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Pairing

/-!
Finite tables for the pinned deterministic Boolean-oracle TM. Renumber
the states, leaving every tape unchanged. Codes may include extraneous
transition tables. Every legal machine has a code with the same steps.
-/
namespace BarrierRoundTrip.OracleCompile
open Complexity
open scoped Classical
noncomputable section

structure Code (r k : ℕ) where
  start : Fin k
  halt : Fin k
  query : Fin k → Option (Fin k × Fin k)
  action : Fin k → Γ → Γ → (Fin r → Γ) → Γ → OracleLocalTransition r (Fin k)

variable {r k : ℕ}

local instance : Fintype (OracleLocalTransition r (Fin k)) :=
  Fintype.ofInjective
    (fun t : OracleLocalTransition r (Fin k) =>
      (t.nextState,t.queryWrite,t.workWrites,t.outputWrite,
        t.inputDir,t.queryDir,t.workDirs,t.outputDir)) (by
    rintro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩
    simp)

set_option synthInstance.maxSize 1024 in
instance : Fintype (Code r k) :=
  Fintype.ofInjective (fun t : Code r k => (t.start,t.halt,t.query,t.action)) (by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
    simp)

def renameAction {Q : Type} (e : Q ≃ Fin k) (t : OracleLocalTransition r Q) :
    OracleLocalTransition r (Fin k) where
  nextState := e t.nextState
  queryWrite := t.queryWrite
  workWrites := t.workWrites
  outputWrite := t.outputWrite
  inputDir := t.inputDir
  queryDir := t.queryDir
  workDirs := t.workDirs
  outputDir := t.outputDir

def renameCfg {Q : Type} (e : Q ≃ Fin k) (x : OracleCfg r Q) : OracleCfg r (Fin k) :=
  ⟨e x.state,x.input,x.query,x.work,x.output⟩

def encode (M : OracleTM r) (e : M.Q ≃ Fin k) : Code r k where
  start := e M.qstart
  halt := e M.qhalt
  query := fun q => (M.queryTransition (e.symm q)).map fun p => (e p.1,e p.2)
  action := fun q i a w o => renameAction e (M.localTransition (e.symm q) i a w o)

/-- A halted configuration is stationary. At local steps b is ignored. -/
def Code.advance (C : Code r k) (x : OracleCfg r (Fin k)) (b : Bool) : OracleCfg r (Fin k) :=
  if x.state = C.halt then x else
    match C.query x.state with
    | some (yes,no) => {x with state := if b then yes else no}
    | none =>
      let t := C.action x.state x.input.read x.query.read (fun i => (x.work i).read) x.output.read
      { state := t.nextState
        input := x.input.move t.inputDir
        query := x.query.writeAndMove t.queryWrite t.queryDir
        work := fun i => (x.work i).writeAndMove (t.workWrites i) (t.workDirs i)
        output := x.output.writeAndMove t.outputWrite t.outputDir }

theorem init_code (M : OracleTM r) (e : M.Q ≃ Fin k) (u : List Bool) :
    OracleCfg.init (n:=r) (encode M e).start u = renameCfg e (M.initCfg u) := rfl

theorem halt_code {M : OracleTM r} (e : M.Q ≃ Fin k) {x : OracleCfg r M.Q}
    (stopped : M.halted x) (b : Bool) :
    (encode M e).advance (renameCfg e x) b = renameCfg e x := by
  rw [Code.advance, ite_eq_left (show (renameCfg e x).state = (encode M e).halt
    from congrArg e stopped)]

theorem step_code {M : OracleTM r} (e : M.Q ≃ Fin k) {O : BooleanOracle}
    {x y : OracleCfg r M.Q} (step : M.step O x = some y) :
    (encode M e).advance (renameCfg e x) (O x.query.oracleQuery) = renameCfg e y := by
  have moving : x.state ≠ M.qhalt := by
    intro h
    rw [OracleTM.step, ite_eq_left h] at step
    contradiction
  rw [OracleTM.step, ite_eq_right moving] at step
  rw [Code.advance, ite_eq_right (show (renameCfg e x).state ≠ (encode M e).halt
    from e.injective.ne moving)]
  simp only [renameCfg,encode,Equiv.symm_apply_apply]
  cases h : M.queryTransition x.state with
  | none =>
    rw [h] at step
    cases step
    rfl
  | some p =>
    rcases p with ⟨yes,no⟩
    rw [h] at step
    cases step
    cases O x.query.oracleQuery <;> rfl

/-- A job specifies a decoder index, the machine's finite data and its
own two clock parameters. There is no single exponent for the list. -/
structure Job where
  channel : ℕ
  coeff : ℕ
  exponent : ℕ
  tapes : ℕ
  states : ℕ
  code : Code tapes states

def Job.number (j : Job) : ℕ :=
  Nat.pair j.channel (Nat.pair j.coeff (Nat.pair j.exponent
    (Nat.pair j.tapes (Nat.pair j.states ((Fintype.equivFin _ j.code).val)))))

theorem Job.number_injective : Function.Injective Job.number := by
  rintro ⟨u,c,d,r,k,t⟩ ⟨v,a,b,s,l,p⟩ h
  simp only [Job.number,Nat.pair_eq_pair] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,same⟩
  have eq : t=p := (Fintype.equivFin _).injective (Fin.ext same)
  rw [eq]

end
end BarrierRoundTrip.OracleCompile

#print axioms BarrierRoundTrip.OracleCompile.step_code
#print axioms BarrierRoundTrip.OracleCompile.Job.number_injective
