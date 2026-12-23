import ScopePhysical
import DuoResult

/-! On the very same complete middle word, the independent-coordinate cubical realization is contractible. This concerns a particular realization, not the topology of a complexity class or of all solutions described by the word. -/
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

open Overall (base legal rows N best highest clean)
open Chambers.Geo (draw agree)

def ceiling (p : Space) : TotalAssignment := fun i => decide (p i≠0)
theorem ceil_corner (p : Space) : corner p (ceiling p) := by
  intro i
  constructor <;> intro h <;> simp [ceiling,h]
theorem forced (g : p∈answers (base z)) (l : i<N z) :
    (¬Overall.observed z i false → p i=1) ∧ (¬Overall.observed z i true → p i=0) := by
  constructor
  · intro v
    by_contra h
    have t := ((rows _ _).mp (g.2 _ (round p))) i l
    rw [show pick p i=false from decide_eq_false h] at t
    exact v t
  intro v
  by_contra h
  have t := ((rows _ _).mp (g.2 _ (ceil_corner p))) i l
  rw [show ceiling p i=true from decide_eq_true h] at t
  exact v t

theorem convex (a : p∈answers (base z)) (b : q∈answers (base z)) (t : I) :
    line p q t∈answers (base z) := by
  obtain ⟨u,v⟩ := along a.1 b.1 t
  refine ⟨u,fun w g => (rows _ _).mpr ?_⟩
  intro i l
  have A := forced a l
  have B := forced b l
  by_contra h
  cases e : w i
  · rw [e] at h
    have r : line p q t i=1 := (v i ((A.1 h).trans (B.1 h).symm)).trans (A.1 h)
    exact Bool.false_ne_true (e.symm.trans ((g i).2 r))
  rw [e] at h
  have r : line p q t i=0 := (v i ((A.2 h).trans (B.2 h).symm)).trans (A.2 h)
  exact Bool.false_ne_true (((g i).1 r).symm.trans e)

theorem chosen_base (g : clean z) : draw (best z)∈answers (base z) := by
  refine ⟨fun i => ?_,fun a h => (rows _ _).mpr ?_⟩
  · unfold draw; split <;> norm_num
  intro i l
  rw [agree h i (show draw (best z) i=draw (best z) i from rfl)]
  exact highest g i l
theorem contracts (g : clean z) : ContractibleSpace ↥(cube (base z)) := by
  apply (Shore.Apex.Single.Fibre.Top.compact _).contractibleSpace_iff.mp
  have h := chosen_base g
  apply Seam.contracts (a:=⟨_,h⟩)
  have c : Continuous (fun v : I×↥(answers (base z)) => v.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact ⟨fun v => line v.2.val (draw (best z)) v.1,Flags.line_c c continuous_const continuous_fst,
    fun v => convex v.2.2 h v.1,fun _ => _root_.Path.source _,fun _ => _root_.Path.target _⟩

theorem flat (h : x∈ThreeSAT.language) :
    ContractibleSpace ↥(cube (base (compress x))) :=
  contracts ((Overall.viable _).mpr ((live_iff _ (good x)).mpr ((live_source x).mpr h)))
theorem whole (φ : CNF) : fibre φ Set.univ=cube φ := Set.inter_univ _
theorem same_cubes (g : same φ ψ) : Nonempty (↥(cube φ) ≃ₕ ↥(cube ψ)) := by
  have h : looks (width φ) Set.univ := fun _ _ _ => Iff.rfl
  have r := exchange g h
  rw [whole,whole] at r
  exact r

theorem separated (g : ¬ContractibleSpace ↥(cube φ)) (h : φ.Is3CNF) (l : live φ) (d : Bool) :
    ¬ContractibleSpace ↥(cube (raw (width φ) φ)) ∧
    ContractibleSpace ↥(cube (base (middle φ))) ∧
    ¬ContractibleSpace ↥(cube (reverse d (middle φ))) := by
  have s := both h (U:=Set.univ) (fun _ _ _ => Iff.rfl) d
  rw [Set.preimage_univ,whole,whole,whole] at s
  obtain ⟨⟨u⟩,⟨v⟩⟩ := s
  exact ⟨mt u.contractibleSpace_iff.mp g,
    contracts ((Overall.viable _).mpr ((live_iff _ h).mpr l)),mt v.contractibleSpace_iff.mpr g⟩

end Geo

end
end KnotRoundTrip.Next.Scope
