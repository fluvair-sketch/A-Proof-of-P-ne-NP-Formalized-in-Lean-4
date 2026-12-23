import ScopeMiddle

/-! Exact criterion for a continuous identity up to homotopy through the product realization. The reverse word program does not have this type, even on a fixed small positive instance. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

namespace Geo
open Chambers.Geo (Space corner cube unit pick round line along)
open Shore.Apex.Single.Fibre.Top (answers short short_c finite extend)
open scoped ContinuousMap
open unitInterval
variable {p q : Space} {U : Set Space}

open Shore.Duo (form word three yes essential)
def through (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :=
  ∃ f : C(X,Y), ∃ g : C(Y,X), (ContinuousMap.id X).Homotopic (g.comp f)

theorem criterion {S T : Set Space} (c : ContractibleSpace ↥T) :
    through ↥S ↥T ↔ ContractibleSpace ↥S := by
  obtain ⟨b,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp c
  constructor
  · rintro ⟨f,g,e⟩
    apply (contractible_iff_id_nullhomotopic _).mpr
    refine ⟨g b,e.trans ?_⟩
    exact Flags.sweep (fun u => (g (H (u.1,f u.2))).val)
      (continuous_subtype_val.comp (g.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk (f.continuous.comp continuous_snd)))))
      (fun u => (g (H _)).2)
      (fun u => congrArg (fun p => (g p).val) (H.map_zero_left (f u)))
      (fun u => congrArg (fun p => (g p).val) (H.map_one_left (f u)))
  intro h
  obtain ⟨a,g⟩ := (contractible_iff_id_nullhomotopic _).mp h
  exact ⟨ContinuousMap.const _ b,ContinuousMap.const _ a,g⟩
def tracks (x : W) := through ↥(cube (source x)) ↥(cube (Overall.base (compress x)))
theorem tracks_iff (h : x∈ThreeSAT.language) :
    tracks x ↔ ContractibleSpace ↥(cube (source x)) := criterion (flat h)

theorem mismatch : ¬tracks (word true) ∧ tracks (word false) := by
  rw [tracks_iff (yes true),tracks_iff (yes false),word,word,decoded_input (three true),
    decoded_input (three false)]
  exact ⟨essential,Shore.Duo.contracts⟩
theorem different :
    Overall.compress (word true) = Overall.compress (word false) ∧
    compress (word true)≠compress (word false) := by
  refine ⟨(Shore.Duo.empty _).trans (Shore.Duo.empty _).symm,fun eq => ?_⟩
  have g := (coding _ _).mp eq
  rw [word,word,decoded_input (three true),decoded_input (three false)] at g
  obtain ⟨k⟩ := same_cubes g
  exact essential (k.contractibleSpace_iff.mpr Shore.Duo.contracts)

theorem pair_control (d : Bool) :
    let F := form true
    ¬ContractibleSpace ↥(cube F) ∧
    ¬ContractibleSpace ↥(cube (raw (width F) F)) ∧
    ContractibleSpace ↥(cube (Overall.base (middle F))) ∧
    ¬ContractibleSpace ↥(cube (reverse d (middle F))) ∧
    same (reverse d (middle F)) F ∧ ¬tracks F.encode := by
  have l : live (form true) := ⟨_,Shore.Duo.extremes _ true⟩
  obtain ⟨a,b,c⟩ := separated essential (three true) l d
  exact ⟨essential,a,b,c,fun w => (reverses _ _ w).trans (returns (three _) w),mismatch.1⟩

end Geo

end
end KnotRoundTrip.Next.Scope
