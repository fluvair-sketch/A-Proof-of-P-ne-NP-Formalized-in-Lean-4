import WholePolarity

/-! The old 633 marker can change the compressed support table at
only one semantic query, extension with variable six set to zero.
On the raw source even this one query is NP-complete. After the
whole operation the literal reader has no need for the old board. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

namespace Sensor

open Elevator.Middle (clause)
variable {φ : CNF}

def asked (d : Bool) (w : W) (v : W) := raw d (Elevator.Screen.base w) v
def testing : Language := {z | opens z}
def event : Language := {x | opens (compress x)}

theorem bound_fp : (fun a => (bind a).encode)∈FP := by
  have q := FPPred.getBit id_mem_FP (UnaryFn.const 0)
  have k := FPPred.getBit id_mem_FP (UnaryFn.const 1)
  have e := Elevator.Middle.write_clause (UnaryFn.const 8) q q q
    (Elevator.Middle.write_clause (f:=fun _ => []) (UnaryFn.const 9) k k k (constFn_mem_FP []))
  exact e
theorem raw_fp (d : Bool) {U V : W → W} (p : U∈FP) (q : V∈FP) :
    (fun z => asked d (U z) (V z))∈FP := by
  have t := mem_FP_comp (Elevator.Screen.uniform d) pairFst_mem_FP
  have h := Cobham.appendFn_mem_FP (mem_FP_comp p t) (mem_FP_comp q bound_fp)
  refine mem_FP_of_eq h fun z => ?_
  simp only [Function.comp_apply,Elevator.Screen.printed,Elevator.Screen.board,Static.pack,
    pairFst_pair,asked,raw,form,CNF.encode_append]

theorem visible : testing∈P := by
  have p : FPPred (fun z => asks z) := Elevator.Middle.test_fp
  have q := FPPred.getBit (Elevator.Middle.col_fp false) (UnaryFn.const 6)
  apply FPPred.mem_P
  exact (p.and q.not).of_iff fun z => by simp [testing,opens,known,observed,Assignment.get]

theorem truth (x : W) : x∈event ↔ supported x 6 false := recovers x 6 false
theorem hit (w : W) (v : W) (l : v.length=2) :
    asked true w v∈event ↔ w∈SAT.language :=
  ((answer true _ v l).2.1.trans ((and_iff_right rfl).trans (Elevator.Screen.holds w)))

theorem complete : NPComplete event := by
  have e : event=(fun x => pair x (List.replicate 6 true)) ⁻¹' query false := by
    ext x
    rw [truth]
    simp only [Set.mem_preimage,query,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,List.length_replicate]
  refine ⟨?_,SAT.NPHard_language.of_reduction ⟨fun w => asked true w [false,false],
    raw_fp true id_mem_FP (constFn_mem_FP _),fun w => (hit w _ rfl).symm⟩⟩
  rw [e]
  exact mem_NP_preimage (mem_FP_pair id_mem_FP (constFn_mem_FP _)) (query_NP false)

theorem true_six (φ : CNF) (d : Bool) (v : W) : supported (raw d φ v) 6 true :=
  (semantic (typed d φ v) _ _).mpr (straight _ _ _)

theorem invariant (d b : Bool) (φ : CNF) (v : W) (i : ℕ) (t : Bool) (h : i≠6 ∨ t=true) :
    known (panel d φ v) i t ↔ known (panel b φ v) i t := by
  rw [panel,panel,recovers,recovers]
  by_cases e : i=6
  · subst i;rw [h.resolve_left (not_not.mpr rfl)]
    exact iff_of_true (true_six _ _ _) (true_six _ _ _)
  exact other _ _ _ _ e _

theorem equal (φ : CNF) (l : v.length=2) (d b : Bool) :
    panel d φ v=panel b φ v ↔ (d=true ∧ φ.Satisfiable ↔ b=true ∧ φ.Satisfiable) := by
  have t := (answer d φ v l).2.1
  have u := (answer b φ v l).2.1
  constructor
  · intro e;rw [←t,←u,e]
  intro p
  apply factors
  intro i k
  rw [←recovers,←recovers]
  by_cases m : i=6 ∧ k=false
  · obtain ⟨rfl,rfl⟩ := m;exact t.trans (p.trans u.symm)
  exact invariant _ _ _ _ i k (or_iff_not_imp_left.mpr fun g =>
    Bool.eq_true_of_not_eq_false (fun f => m ⟨not_not.mp g,f⟩))

theorem physical (φ : CNF) (l : v.length=2) :
    (∀ p, PNP.TriangleSimulation.symbolAt (Elevator.Screen.board false φ) p≠
      PNP.TriangleSimulation.symbolAt (Elevator.Screen.board true φ) p ↔ Elevator.Screen.zone p) ∧
    (panel false φ v=panel true φ v ↔ ¬φ.Satisfiable) ∧
    (∀ i t, i≠6 ∨ t=true →
       (known (panel false φ v) i t ↔ known (panel true φ v) i t)) ∧
    (∀ d, (opens (panel d φ v) ↔ Elevator.Circuit.twoSides (Elevator.Screen.board d φ) v) ∧
      (¬opens (panel d φ v) ↔ Elevator.Circuit.completeAt (Elevator.Screen.board d φ) v)) := by
  refine ⟨Elevator.Screen.actual _,?_,invariant _ _ _ _,fun d =>
    ⟨(answer d φ v l).2.2.1,(answer d φ v l).2.2.2.1⟩⟩
  simp [equal φ l]
end Sensor
end
end KnotRoundTrip.Next.Overall
