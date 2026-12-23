import MeshOnto
import Mathlib.Topology.Homeomorph.Lemmas

/-! Topological realization of the barycentric subdivision. Prove
compactness of the comparison simplex including the zero extension,
so bijectivity of the forward continuous map gives a homeomorphism. -/
namespace KnotRoundTrip.Next.Subdivision
open Finset
open Chambers.Geo (Space)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Mesh V} {p q : Space} {x : V → ℝ}
  {i j : ℕ} {a : V}


theorem all_closed {ι : Sort*} {P : Space → ι → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h
theorem both {P Q : Space → Prop} (a : IsClosed {x | P x}) (b : IsClosed {x | Q x}) :
    IsClosed {x | P x ∧ Q x} := a.inter b

theorem closed (G : Flags.Graph) : IsClosed (Flags.simplex G) := by
  apply both _ (isClosed_eq (Flags.mass_c G) continuous_const)
  unfold Flags.face Flags.fits Flags.compatible Flags.unit
  refine both (both (all_closed fun i => ?_) (all_closed fun i => all_closed fun _ => ?_))
    (all_closed fun i => all_closed fun _ => all_closed fun j => all_closed fun _ =>
      all_closed fun _ => ?_)
  · exact (isClosed_Icc.preimage (continuous_apply i))
  · exact isClosed_eq (continuous_apply i) continuous_const
  exact (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_apply j) continuous_const)

theorem compact (G : Flags.Graph) : IsCompact (Flags.simplex G) := by
  have p : IsCompact (Set.pi Set.univ (fun _ : ℕ => Set.Icc (0:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  exact p.of_isClosed_subset (closed _) fun _ m i _ => m.1.1.1 i

theorem bary_c (K : Mesh V) : Continuous (bary K) := by
  apply continuous_pi
  intro a
  have t (i) : Continuous (fun x : Space => part K x i a) := by
    by_cases l : a∈label K i
    · simp only [part,ite_eq_left l,value]
      exact (continuous_apply _).div_const _
    simp only [part,ite_eq_right l];exact continuous_const
  unfold bary
  exact continuous_finsetSum _ fun i _ => t i

def send (K : Mesh V) (p : ↥(Flags.simplex (graph K))) : ↥(carrier K) :=
  ⟨bary K p.val,into p.2⟩
theorem bijective (K : Mesh V) : Function.Bijective (send K) := by
  constructor
  · exact fun p q e => Subtype.ext (determined (from_simplex p.2) (from_simplex q.2)
      (congrArg Subtype.val e))
  intro x
  obtain ⟨p,t,e⟩ := generate x
  exact ⟨⟨p,t⟩,Subtype.ext e⟩

def subdivide (K : Mesh V) : ↥(Flags.simplex (graph K)) ≃ₜ ↥(carrier K) := by
  letI : CompactSpace ↥(Flags.simplex (graph K)) :=
    isCompact_iff_compactSpace.mp (compact _)
  exact Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective _ (bijective K))
    (((bary_c K).comp continuous_subtype_val).subtype_mk _)

end
end KnotRoundTrip.Next.Subdivision
