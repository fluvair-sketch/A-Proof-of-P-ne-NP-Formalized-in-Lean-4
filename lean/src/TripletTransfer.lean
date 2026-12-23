import KeepNormalize
import TripletProblem
import TripletSpace
import TripletMap

/-! A single, uniformly computable pair of physical KEEP frames.
Their bad-time sets coincide point for point. Each one is homotopy
equivalent to the discrete set of satisfying source labels. -/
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

def count (z : Bits) := Paired.total (board z true) (board z false)
def frame (z : Bits) (b : Bool) := Paired.shell (Pick.arity (count z)) b
def timeSet (z : Bits) (b : Bool) :=
  Paired.locus (board z true) (board z false) (frame z b)
def tape (z : Bits) := Paired.accept (board z true) (board z false)
theorem common_size (z : Bits) : count z=Blend.scale (emit true z) (emit false z) := by
  rw [count,Paired.total,CNF.encode_append,List.length_append];rfl
theorem width_fp : UnaryFn (fun z => Pick.arity (count z)) := by
  have u := Cobham.appendFn_mem_FP (fast true) (fast false)
  have w := Pick.clock.comp u
  exact w.of_eq fun z => by rw [List.length_append,common_size];rfl
theorem frame_fp (b : Bool) : (fun z => frame z b)∈FP := Paired.fp width_fp b
theorem different (z : Bits) : Function.Injective (frame z) := Paired.distinct _
theorem coincidence (z : Bits) (b c : Bool) : timeSet z b=timeSet z c := by
  obtain ⟨s,k⟩ := Pick.frames (count z)
  ext p
  exact (Paired.slice (Paired.issued _ b) k (typed _ true) (typed _ false)).trans
    (Paired.slice (Paired.issued _ c) k (typed _ true) (typed _ false)).symm
def transfer (h : Overall.clean z) (b : Bool) : ↥(timeSet z b) ≃ₕ Target z :=
  (Paired.equivalent (Paired.issued _ b) (typed _ true) (typed _ false)).trans (equivalent h)

theorem exact_middle (x : Bits) :
    let z := Tandem.middle x
    Elevator.Middle.asks z ∧ Function.Injective (frame z) ∧
      timeSet z true=timeSet z false ∧
      (∀ b, Nonempty (↥(timeSet z b) ≃ₕ Target z)) ∧
      (∀ b, (timeSet z b).Nonempty ↔ x∈SAT.language) := by
  let z := Tandem.middle x
  have h : Overall.clean z := (Overall.viable _).mpr (Overall.yes x)
  refine ⟨(Overall.verdict _).mpr (Overall.yes x),different _,coincidence _ _ _,
    fun b => ⟨transfer h b⟩,fun b => ?_⟩
  have g : (∃ r, live z r) ↔ x∈SAT.language := (core z).trans (Tandem.original x)
  constructor
  · rintro ⟨p,u⟩
    have k := (transfer h b).toFun ⟨p,u⟩
    exact g.mp ⟨_,k.2⟩
  intro a
  obtain ⟨t,e⟩ := g.mpr a
  have q := (transfer h b).invFun ⟨t,e⟩
  exact ⟨_,q.2⟩

end
end KnotRoundTrip.Next.Shore.Triplet
