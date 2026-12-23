import OracleDiagonal
import MachineCodes
import Complexitylib.Models.TuringMachine.Oracle

/-!
Compile the library's deterministic Boolean-oracle TMs to bounded
adaptive trees and apply one global diagonalization. A decoder of an
oracle string can request one field element at any slice and report an
arbitrary bit of its answer. Constant trees allow arbitrary side data
fixed before the hidden oracle is selected.
-/
namespace BarrierRoundTrip.OracleCompile
open Complexity OracleDiagonal Finset
open scoped Classical
noncomputable section

abbrev Session {ι : Type*} (K : ι → Type) := List Bool → Tree K

variable {ι : Type*} {K : ι → Type} {r k : ℕ}

def oracle [∀ i, Field (K i)] (D : Session K) (A : Oracle K) : BooleanOracle :=
  fun w => (D w).run A

def bind (T : Tree K) (F : Bool → Tree K) : Tree K :=
  match T with
  | .leaf b => F b
  | .ask m i x next => .ask m i x (fun z => bind (next z) F)

theorem run_bind [∀ i, Field (K i)] (T : Tree K) (F : Bool → Tree K) (A : Oracle K) :
    (bind T F).run A = (F (T.run A)).run A := by
  induction T with
  | leaf => rfl
  | ask m i x next ih =>
    rw [bind,Tree.run,Tree.run]
    exact ih _

theorem cost_bind [∀ i, Fintype (K i)] (T : Tree K) (F : Bool → Tree K)
    (t : ℕ) (bound : ∀ b, (F b).depth ≤ t) :
    (bind T F).depth ≤ T.depth + t := by
  induction T with
  | leaf b => simpa only [bind,Tree.depth,Nat.zero_add] using bound b
  | ask m i x next ih =>
    rw [bind,Tree.depth,Tree.depth,Nat.add_right_comm _ 1 t]
    apply Nat.succ_le_succ
    exact Finset.sup_le fun z mem => (ih z).trans
      (Nat.add_le_add_right (Finset.le_sup (f:=fun y => (next y).depth) mem) t)

/-- Count down a fixed clock. For simplicity one answer is available
at every tick. The finite control ignores it on local steps and after
halting. Thus at most one query to the hidden oracle is charged per tick. -/
def compile (D : Session K) (C : Code r k) : ℕ → OracleCfg r (Fin k) → Tree K
  | 0, x => .leaf (decide (x.output.cells 1 = Γ.one))
  | t+1, x => bind (D x.query.oracleQuery) (fun b => compile D C t (C.advance x b))

theorem cost_compile [∀ i, Fintype (K i)] (D : Session K) (cheap : ∀ w, (D w).depth ≤ 1)
    (C : Code r k) (t : ℕ) (x : OracleCfg r (Fin k)) :
    (compile D C t x).depth ≤ t := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [compile]
    apply (cost_bind _ _ t (fun b => ih _)).trans
    exact (Nat.add_le_add_right (cheap _) t).trans_eq (Nat.add_comm 1 t)

section Correctness
variable [∀ i, Field (K i)] {M : OracleTM r}

private theorem after_halt (D : Session K) (A : Oracle K) (e : M.Q ≃ Fin k)
    (x : OracleCfg r M.Q) (halt : M.halted x) (t : ℕ) :
    (compile D (encode M e) t (renameCfg e x)).run A =
      decide (x.output.cells 1 = Γ.one) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [compile,run_bind]
    exact (congrArg (fun z => (compile D (encode M e) t z).run A)
      (halt_code e halt _)).trans ih

theorem simulate (D : Session K) (A : Oracle K) (e : M.Q ≃ Fin k)
    {x y : OracleCfg r M.Q} {steps t : ℕ}
    (run : M.reachesIn (oracle D A) steps x y) (halt : M.halted y) (le : steps ≤ t) :
    (compile D (encode M e) t (renameCfg e x)).run A =
      decide (y.output.cells 1 = Γ.one) := by
  induction run generalizing t with
  | zero => exact after_halt D A e _ halt _
  | step h _ ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [compile,run_bind]
      exact (congrArg (fun z => (compile D (encode M e) t z).run A)
        (step_code e h)).trans (ih halt (Nat.le_of_succ_le_succ le))

/-- Exactly the per-input clause in OracleTM.DecidesInTime, with
the input, step limit and required decision specified separately. -/
def CorrectAt (machine : OracleTM r) (O : BooleanOracle)
    (input : List Bool) (t : ℕ) (target : Prop) : Prop :=
  ∃ cfg time, time ≤ t ∧ machine.reachesIn O time (machine.initCfg input) cfg ∧
    machine.halted cfg ∧ (target → cfg.output.cells 1 = Γ.one) ∧
    (¬target → cfg.output.cells 1 = Γ.zero)

theorem correct_at (D : Session K) (A : Oracle K) (e : M.Q ≃ Fin k)
    (input : List Bool) (t : ℕ) (target : Prop)
    (ok : CorrectAt M (oracle D A) input t target) :
    (compile D (encode M e) t (OracleCfg.init (encode M e).start input)).run A = true
      ↔ target := by
  obtain ⟨cfg,time,le,run,stop,yes,no⟩ := ok
  rw [init_code, simulate D A e run stop le, decide_eq_true_eq]
  refine ⟨fun one => ?_,yes⟩
  by_contra bad
  rw [no bad] at one
  contradiction

end Correctness

def task (D : ℕ → Session K) (j : Job) (n : ℕ) : Tree K :=
  compile (D j.channel) j.code (j.coeff * (n+1)^j.exponent)
    (OracleCfg.init j.code.start (List.replicate n false))

def listing (D : ℕ → Session K) : Family K := fun i n =>
  if h : ∃ j : Job, j.number = i then task D h.choose n else .leaf false

theorem listed (D : ℕ → Session K) (j : Job) : listing D j.number = task D j := by
  funext n
  have hit : ∃ x : Job, x.number = j.number := ⟨j,rfl⟩
  rw [listing,dite_eq_left hit,Job.number_injective hit.choose_spec]

theorem budget [∀ i, Fintype (K i)] (D : ℕ → Session K)
    (cheap : ∀ j w, (D j w).depth ≤ 1) :
    ∀ i, ∃ c d : ℕ, ∀ n, (listing D i n).depth ≤ c * (n+1)^d := by
  intro i
  by_cases h : ∃ j : Job, j.number = i
  · obtain ⟨j,rfl⟩ := h
    rw [listed]
    exact ⟨j.coeff,j.exponent,fun n => cost_compile _ (cheap j.channel) _ _ _⟩
  · refine ⟨0,0,fun n => ?_⟩
    rw [listing,dite_eq_right h]
    exact Nat.zero_le _

variable [∀ i, Field (K i)] [∀ i, Fintype (K i)]

/-- The same A defeats all tape counts, all finite state types,
all polynomial clocks and any specified countable family of decoders.
At arbitrarily large lengths a fixed all-false input witnesses failure. -/
theorem unbounded_errors (D : ℕ → Session K) (cheap : ∀ j w, (D j w).depth ≤ 1) :
    ∃ A : Oracle K, ∀ (j r : ℕ) (M : OracleTM r) (c d limit : ℕ), ∃ n > limit,
      ¬ CorrectAt M (oracle (D j) A) (List.replicate n false)
        (c * (n+1)^d) ((A n).label = true) := by
  obtain ⟨A,wrong⟩ := OracleDiagonal.polynomial (listing D) (budget D cheap)
  refine ⟨A,fun j r M c d limit => ?_⟩
  let e := Fintype.equivFin M.Q
  let x : Job := ⟨j,c,d,r,Fintype.card M.Q,encode M e⟩
  obtain ⟨n,large,miss,_,_⟩ := wrong x.number limit
  rw [listed] at miss
  refine ⟨n,large,fun ok => miss ?_⟩
  exact (correct_at (D j) A e _ _ _ ok).trans (HiddenPanel.short_panel _ _).symm

theorem separation_many (D : ℕ → Session K) (cheap : ∀ j w, (D j w).depth ≤ 1) :
    ∃ A : Oracle K, ∀ (j r : ℕ) (M : OracleTM r) (c d : ℕ),
      ¬ M.DecidesInTime (oracle (D j) A) {x : List Bool | (A x.length).label = true}
        (fun n => c * (n+1)^d) := by
  obtain ⟨A,miss⟩ := unbounded_errors D cheap
  refine ⟨A,fun j r M c d solves => ?_⟩
  obtain ⟨n,_,no⟩ := miss j r M c d 0
  apply no
  have ok := solves (List.replicate n false)
  change CorrectAt M (oracle (D j) A) (List.replicate n false)
    (c * ((List.replicate n false).length+1)^d)
    ((A (List.replicate n false).length).label = true) at ok
  rw [List.length_replicate] at ok
  exact ok

theorem separation (D : Session K) (cheap : ∀ w, (D w).depth ≤ 1) :
    ∃ A : Oracle K, ∀ (r : ℕ) (M : OracleTM r) (c d : ℕ),
      ¬ M.DecidesInTime (oracle D A) {x : List Bool | (A x.length).label = true}
        (fun n => c * (n+1)^d) := by
  obtain ⟨A,h⟩ := separation_many (fun _ => D) (fun _ => cheap)
  exact ⟨A,h 0⟩

end
end BarrierRoundTrip.OracleCompile

#print axioms BarrierRoundTrip.OracleCompile.cost_compile
#print axioms BarrierRoundTrip.OracleCompile.simulate
#print axioms BarrierRoundTrip.OracleCompile.budget
#print axioms BarrierRoundTrip.OracleCompile.unbounded_errors
#print axioms BarrierRoundTrip.OracleCompile.separation_many
#print axioms BarrierRoundTrip.OracleCompile.separation
