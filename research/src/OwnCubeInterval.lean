import OwnCubeInitMove
import OwnCubeMigrateActual
import OwnCubeAliases

/-! A row-by-row transport theorem for a fixed native code. For a
target between two equal-width pages, every noninitial test is
literally a test from one endpoint. An initial test needs a donor
matching at most two positions of the binary payload. -/
namespace CoastlineQ.Own.Cube.Migrate
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {k : ℕ} (A : TM k) {i j l h : ℕ} {C : RawCircuit} {r : Bits} {T : Finset Bits}

abbrev Same (i j : ℕ) := (Shore.page A i).length=(Shore.page A j).length
def Matches (i j u v : ℕ) := ¬changed A i j u ∧ ¬changed A i j v
def On (d : ℕ) (C : RawCircuit) (r : Bits) := Shore.rawTest (Shore.page A d) C.encode r=[true]

private theorem both {P : Fin 2 → Prop} (p : P 0) (q : P 1) : ∀ t, P t := by
  intro t
  fin_cases t
  · exact p
  exact q

set_option maxHeartbeats 625000 in
theorem middle {P : ℕ → Prop} (lo : l ≤ i) (hi : i≤h) (small : Same A i l)
    (big : Same A i h) (low : P l) (high : P h)
    (pair : ∀ u v, ∃ j, P j ∧ Same A i j ∧ Matches A i j u v) (C : RawCircuit) (r : Bits) :
    ∃ j, P j ∧ Same A i j ∧
      Shore.rawTest (Shore.page A i) C.encode r=Shore.rawTest (Shore.page A j) C.encode r := by
  cases e : decode A i r with
  | none =>
    have a := malformed A small C e
    exact ⟨l,low,small,a.1.trans a.2.symm⟩
  | some trial =>
    cases trial with
    | forbid t m a v => exact ⟨l,low,small,forbid A small C e⟩
    | closure t m a v =>
      by_cases lower : Across A i l m.inputHead
      · have skip : ¬Across A i h m.inputHead := by unfold Across at *;omega
        exact ⟨h,high,big,keep A big C e skip⟩
      exact ⟨l,low,small,keep A small C e lower⟩
    | initial a =>
      let z := fun t => (index A (a t)).getD 0
      obtain ⟨j,p,s,m0,m1⟩ := pair (z 0) (z 1)
      refine ⟨j,p,s,init A s C e ?_⟩
      rintro ⟨t,u,e',bad⟩
      have m := both (P:=fun k => ¬changed A i j (z k)) m0 m1 t
      change ¬changed A i j (z t) at m
      rw [show z t=u by simp [z,e']] at m
      exact m bad

theorem demand_iff (i : ℕ) (C : RawCircuit) (r : Bits) :
    demand (Shore.page A i) C.encode r ↔ On A i C r := by
  have valid : Shore.page A i ∈ Shore.dom := NativeSafety.uniformCompactDomain_own A i
  rw [demand,Shore.applies,and_iff_right valid]
  rfl

/-- Each row may use its own donors, but C is not reselected. -/
def Imported (i : ℕ) (C : RawCircuit) (r : Bits) :=
  (∃ l ≤ i, Same A i l ∧ On A l C r) ∧
  (∃ h ≥ i, Same A i h ∧ On A h C r) ∧
  ∀ u v, ∃ j, On A j C r ∧ Same A i j ∧ Matches A i j u v

theorem imported (i : ℕ) (C : RawCircuit) (r : Bits) :
    Imported A i C r ↔ On A i C r := by
  constructor
  · rintro ⟨⟨l,lo,s,a⟩,⟨h,hi,t,b⟩,c⟩
    obtain ⟨j,yes,_,eq⟩ := middle A (P:=fun d => On A d C r) lo hi s t a b c C r
    exact eq.trans yes
  intro yes
  exact ⟨⟨i,le_rfl,rfl,yes⟩,⟨i,le_rfl,rfl,yes⟩,
    fun u v => ⟨i,yes,rfl,fun e => e rfl,fun e => e rfl⟩⟩

theorem fitting (fee : C.encode.length≤(Shore.page A i).length^3)
    (rows : ∀ r∈T, Imported A i C r) : fits (Shore.page A i) T :=
  ⟨C.encode,fee,fun r m => (demand_iff A i C r).mpr ((imported A i C r).mp
    (rows r (Finset.mem_toList.mp m)))⟩

theorem refusal (core : Core (Shore.page A i) T) (fee : C.encode.length≤(Shore.page A i).length^3) :
    ∃ r∈T, ¬On A i C r ∧
      ((∀ l ≤ i, Same A i l → ¬On A l C r) ∨ (∀ h ≥ i, Same A i h → ¬On A h C r) ∨
        ∃ u v, ∀ j, Same A i j → Matches A i j u v → ¬On A j C r) := by
  have fail : ¬∀ r∈T, Imported A i C r := fun rows => core.whole (fitting A fee rows)
  obtain ⟨r,h⟩ := not_forall.mp fail
  obtain ⟨m,miss⟩ := not_imp.mp h
  refine ⟨r,m,mt (imported A i C r).mpr miss,?_⟩
  by_contra! denied
  obtain ⟨⟨l,a,s,g⟩,⟨h,b,t,f⟩,u⟩ := denied
  apply miss
  refine ⟨⟨l,a,s,g⟩,⟨h,b,t,f⟩,fun z w => ?_⟩
  obtain ⟨j,len,agree,ok⟩ := u z w
  exact ⟨j,ok,len,agree⟩

end
end CoastlineQ.Own.Cube.Migrate
#print axioms CoastlineQ.Own.Cube.Migrate.middle
#print axioms CoastlineQ.Own.Cube.Migrate.fitting
#print axioms CoastlineQ.Own.Cube.Migrate.refusal
