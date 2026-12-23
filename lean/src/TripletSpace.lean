import TripletFreeze
import SeamTravel

/-! The two-board solution complex retracts onto a discrete
copy of the *original* satisfying occurrence labels. The target
count is exact, without a square or an auxiliary mask factor. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {s : Data} {u v : TotalAssignment}

open Chambers.Geo (Space cube corner line along unit draw pick round agree finite_support)
open unitInterval
open scoped ContinuousMap
variable {p q : Space} {r : Label z}

abbrev X (z : Bits) := ↥(cube (joint z))
theorem visible (z : Bits) : Continuous (fun p : X z => label z (pick p.val)) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  rw [continuous_bool_rng true]
  let w := addr z (varAt z j i)
  have v : Continuous (fun p : X z => p.val w) :=
    (continuous_apply w).comp continuous_subtype_val
  change IsClopen {p : X z | decide (p.val w=1)=true}
  simp only [decide_eq_true_iff]
  refine ⟨isClosed_eq v continuous_const,?_⟩
  have a : {p : X z | p.val w=1}={p : X z | 0 < p.val w} := by
    ext p
    change p.val w=1 ↔ 0 < p.val w
    rw [show p.val w=draw (pick p.val) w from source_bit p.2 j i,draw]
    split <;> simp
  rw [a]
  exact isOpen_lt continuous_const v

def project (z : Bits) : C(X z,Target z) :=
  ⟨fun p => ⟨label z (pick p.val),active (p.2.2 _ (round p.val)).2⟩,(visible z).subtype_mk _⟩
def sectionAt (h : Overall.clean z) : C(Target z,X z) :=
  ⟨fun r => ⟨draw (vertex_for h r).choose,Chambers.Geo.include_vertex
    (vertex_for h r).choose_spec.1⟩,continuous_of_discreteTopology⟩
theorem section_ok (h : Overall.clean z) (r : Target z) :
    project z (sectionAt h r)=r := by
  let u := (vertex_for h r).choose
  have eq : pick (draw u)=u := by
    funext i
    cases d : u i <;> simp [pick,draw,d]
  apply Subtype.ext
  change label z (pick (draw u))=r.val
  rw [eq]
  exact (vertex_for h r).choose_spec.2

theorem collapse (h : Overall.clean z) :
    (ContinuousMap.id _).Homotopic ((sectionAt h).comp (project z)) := by
  let M := (sectionAt h).comp (project z)
  have c : Continuous (fun t : I×X z => t.2.val) := continuous_subtype_val.comp continuous_snd
  have d : Continuous (fun t : I×X z => (M t.2).val) :=
    continuous_subtype_val.comp (M.continuous.comp continuous_snd)
  refine Flags.sweep (fun t => line t.2.val (M t.2).val t.1)
    (Flags.line_c c d continuous_fst) (fun t => ?_) (fun _ => _root_.Path.source _)
    (fun _ => _root_.Path.target _)
  exact (interval t.2.2 (M t.2).2
    (congrArg Subtype.val (section_ok h (project z t.2)).symm) _).1
def equivalent (h : Overall.clean z) : X z ≃ₕ Target z where
  toFun := project z
  invFun := sectionAt h
  left_inv := (collapse h).symm
  right_inv := by
    have e : (project z).comp (sectionAt h)=ContinuousMap.id _ :=
      ContinuousMap.ext (section_ok h)
    rw [e]

end
end KnotRoundTrip.Next.Shore.Triplet
