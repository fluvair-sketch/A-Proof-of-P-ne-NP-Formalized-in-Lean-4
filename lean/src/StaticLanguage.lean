import StaticValue
import PinnedCheck
import UniformStack

/-! The input consists only of a formula and a unary length. No machine,
verifier, or truth table is passed as part of the input. One can either
test the scalar K15 total, or require the exact diagonal relation. -/
namespace BarrierRoundTrip.Static
open Complexity LivePairs FixedTests SecondExchange
open Weave.OddCube (Corner)
open PanelFormula (candidate)
open Pinned (easy)
open scoped Classical
noncomputable section

def base (y : W) : Query := (pairFst y,[])
def valid (y a : W) :=
  pair (pairFst y) (List.replicate a.length true) = y ∧
  Board.geometry 2 (base y) (main a) ∧ positive (base y) a

def scalar : Language := {y | ∃ a, valid y a ∧ value (base y) a = 1}
def named : Language := {y | ∃ a, valid y a ∧ Square 2 (base y) (main a)}
def released : Language := {y | ∃ a, valid y a ∧ packed (base y) ∈ Board.language 2}

theorem bound {y a : W} (ok : valid y a) : a.length ≤ y.length := by
  have len := congrArg List.length ok.1
  rw [pair_length,List.length_replicate] at len
  omega

theorem entry_fp {a : W → W} (ha : a ∈ FP) (i j : Slot 7) :
    (fun z => main (a z) i j) ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP _) ha

theorem valid_fp {y a : W → W} (hy : y ∈ FP) (ha : a ∈ FP) :
    FPPred (fun z => valid (y z) (a z)) := by
  have x := mem_FP_comp hy pairFst_mem_FP
  have canon := Board.eq_fp (mem_FP_pair x (UnaryFn.length ha).mem_FP) hy
  have geom := Board.geometry_fp 2 x (constFn_mem_FP []) (fun z => main (a z)) (entry_fp ha)
  have diag : FPPred (fun z => positive (base (y z)) (a z)) := by
    unfold positive Board.diagonal
    exact Context.finite_all fun i => Board.ext_fp x (entry_fp ha i i)
      (Cobham.appendFn_mem_FP (constFn_mem_FP easy) ha)
  exact canon.and (geom.and diag)

def rules (i j : Corner) : Language := {t |
  let y := pairFst (pairFst t)
  let a := pairSnd (pairFst t)
  valid y a ∧ Follow.Ext (cell (base y) (main a) (e i) (e j)) (pairSnd t)}

theorem public_rules : UniformStack.publicRules rules := by
  intro i j
  have y := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have read := Board.ext_fp (mem_FP_comp y pairFst_mem_FP) (entry_fp a (e i) (e j))
    pairSnd_mem_FP
  exact FPPred.mem_P ((valid_fp y a).and read)

theorem flag (y a : W) (i j : Corner) :
    UniformStack.cells (Polynomial.X+1) rules (pair y a) i j = true ↔
      valid y a ∧ yes (cell (base y) (main a) (e i) (e j)) := by
  rw [UniformStack.cells,decide_eq_true_eq,mem_polyExistsLang]
  simp only [rules,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨w,_,ok,hit⟩; exact ⟨ok,w,hit⟩
  · rintro ⟨ok,w,hit⟩
    refine ⟨w,?_,ok,hit⟩
    have le : w.length ≤ (pairFst y).length+1 := SAT.ThreeSAT.witness_length_le _ _ hit.1
    have := pairFst_length_le y
    rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,pair_length]
    omega

theorem raw_signal (y a : W) :
    LocalNatural.total K15Code.f (UniformStack.cells (Polynomial.X+1) rules (pair y a)) = 1 ↔
      valid y a ∧ value (base y) a = 1 := by
  rw [Observations.original_fold]
  by_cases ok : valid y a
  · have eq : UniformStack.cells (Polynomial.X+1) rules (pair y a) =
        truthRow (base y) (main a) := by
      funext i j
      apply Bool.eq_iff_iff.mpr
      rw [flag,and_iff_right ok,truthRow,decide_eq_true_eq]
    rw [eq,and_iff_right ok]
    rfl
  · have eq : UniformStack.cells (Polynomial.X+1) rules (pair y a) =
        fun _ _ => false := by
      funext i j
      exact Bool.eq_false_of_not_eq_true fun h => ok ((flag _ _ _ _).mp h).1
    rw [eq,total_const]
    simp [ok]

theorem scalar_eq :
    scalar = UniformStack.lang K15Code.f Polynomial.X (Polynomial.X+1) rules := by
  ext y
  simp only [scalar,UniformStack.lang,Set.mem_ofPred_eq,Polynomial.eval_X,raw_signal]
  exact ⟨fun ⟨a,ok,one⟩ => ⟨a,bound ok,ok,one⟩,fun ⟨a,_,r⟩ => ⟨a,r⟩⟩

theorem scalar_upper : scalar ∈ SigmaP 2 := by
  rw [scalar_eq]
  exact UniformStack.upper _ _ _ public_rules

end
end BarrierRoundTrip.Static

#print axioms BarrierRoundTrip.Static.valid_fp
#print axioms BarrierRoundTrip.Static.raw_signal
#print axioms BarrierRoundTrip.Static.scalar_upper
