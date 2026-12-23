import FeasibleClosure
import VLUniform

/-! The prefix of ordinary SAT data, printed as tautological 3-clauses,
can carry an arbitrary finite tag. This always gives a genuine,
independently verifiable middle YES instance. Each tag bit can be queried
by a single P language and the obstruction is unchanged. -/
namespace KnotRoundTrip.Next.Feasible
open Complexity Complexity.SAT BarrierRoundTrip Filter
open Stars (W)
open VerifierLift.Control (label prefixCode joined)
open Spot.Ordered (obstruction)
open scoped Classical
noncomputable section

def padded (v x : W) := prefixCode v ++ ThreeSAT.reduction x
def run (v x : W) := NameSwap.panel (padded v x)
def test (j : ℕ) : Language := {z | Assignment.get (Spot.data z) (14*j)=true}

theorem poly (v : W) : run v∈FP := by
  have f := Cobham.appendFn_mem_FP (constFn_mem_FP (prefixCode v)) ThreeSAT.reduction_mem_FP
  have h := mem_FP_comp f NameSwap.panel_fp
  exact h

theorem admissible (v x : W) : JointObservation.supported (run v x) :=
  JointObservation.honest _

theorem guard (v x : W) : padded v x∈SAT.language ↔ x∈SAT.language := by
  obtain ⟨φ,h,l⟩ := Lift.canonical x
  have t : padded v x=label v φ := by rw [padded,h,joined]
  have shape := VerifierLift.Control.exact_label v l
  have r : label v φ∈ThreeSAT.language ↔ label v φ∈SAT.language := by
    rw [ThreeSAT.language_eq_cnfsat_inter_syntax,Set.mem_inter_iff]
    exact and_iff_left ((ThreeSAT.Syntax.encode_mem_language_iff _).mpr shape)
  have e : x∈SAT.language ↔ φ.Satisfiable := by
    rw [ThreeSAT.mem_language_iff_reduction_mem,h,ThreeSAT.encode_mem_language_iff,
      and_iff_right l]
  rw [t,e,←r,label,ThreeSAT.encode_mem_language_iff,and_iff_right shape]
  have tautology (u : W) : CNF.eval u (v.map VerifierLift.Public.tag)=true := by
    apply List.all_eq_true.mpr
    intro c m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    exact VerifierLift.Public.tag_ok u b
  unfold CNF.Satisfiable
  exact exists_congr fun a => by rw [CNF.eval_append,tautology,Bool.true_and]

theorem reflects (v x : W) : run v x∈obstruction ↔ x∈SAT.language := by
  rw [Spot.Ordered.complete_problem.1]
  exact (Spot.active _ _).trans (guard _ _)

theorem test_P (j : ℕ) : test j∈P :=
  FPPred.mem_P (FPPred.getBit (Elevator.Middle.col_fp false) (UnaryFn.const (14*j)))

theorem at_bit (v x : W) (j : ℕ) (h : j<v.length) :
    run v x∈test j ↔ v[j]=true := by
  obtain ⟨φ,e,_⟩ := Lift.canonical x
  change Assignment.get (Spot.data (run v x)) (14*j)=true ↔ _
  rw [Spot.data,run,NameSwap.entire,padded,e,←joined]
  exact (congrArg (·=true) (VerifierLift.Public.read_tag v φ j h)).to_iff

def segment (a : Stream) (n : ℕ) : W := (List.range n).map a

theorem encoded {n j : ℕ} (a : Stream) (x : W) (h : j<n) :
    run (segment a n) x∈test j ↔ a j=true := by
  rw [at_bit _ _ _ (show j<(segment a n).length by simpa [segment] using h)]
  simp only [segment,List.getElem_map,List.getElem_range]

end
end KnotRoundTrip.Next.Feasible
