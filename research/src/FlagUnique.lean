import FlagRetraction

/-! Exactly one disconnected real fiber, a contractible lower
part, and on B a strong deformation over the entire solution base.
There is no promise on the graph encoded in the public request. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}
open TapeCuts (skip)
open Spot (project rest data)
open Spot.Free (board)

open scoped ContinuousMap

def lower (G : Graph) (d : Bool) (w : W) (y : Space) :=
  {p | p∈fiber G d (board w) y ∧ (d=false → p 2=0)}
def exception (G : Graph) (w : W) (y : Space) :=
  y∈cube (Elevator.Middle.expand (board w)) ∧ ¬IsConnected (fiber G false (board w) y)

theorem contract (G : Graph) (d : Bool) (t : y∈cube (Elevator.Middle.expand (board w))) :
    ContractibleSpace ↥(lower G d w y) := by
  rw [contractible_iff_id_nullhomotopic]
  let e : ↥(lower G d w y) → Region G d w := fun p => ⟨p.val,p.2.1.1,p.2.2⟩
  have c : Continuous e := continuous_subtype_val.subtype_mk _
  let v : ↥(lower G d w y) := ⟨_,section_low G d t,fun _ => rfl⟩
  obtain ⟨H,j,l,r,p⟩ := deformation G d w
  refine ⟨v,sweep (fun x => H (x.1,e x.2))
    (j.comp (continuous_fst.prodMk (c.comp continuous_snd))) ?_
    (fun _ => l _) ?_⟩
  · intro a
    have b := p a.1 (e a.2)
    exact ⟨⟨b.1.1,b.2.1.trans a.2.property.1.2⟩,b.1.2⟩
  intro u
  rw [r,anchor,put,show shown (e u)=y from u.2.1.2];rfl

theorem ordinary (G : Graph) (d : Bool) (t : y∈cube (Elevator.Middle.expand (board w)))
    (h : d=true ∨ y≠0) : ContractibleSpace ↥(fiber G d (board w) y) := by
  have e : fiber G d (board w) y=lower G d w y := by
    ext p
    refine ⟨fun a => ⟨a,fun u => ?_⟩,And.left⟩
    have m : y≠0 := h.resolve_left (by rw [u];decide)
    have a0 := (corners a).2.1.2.resolve_right m
    exact (zero_wire G _ p).symm.trans a0
  rw [e];exact contract G d t

theorem apart (G : Graph) (w : W) :
    ¬IsPreconnected (fiber G false (board w) 0) := by
  intro h
  let a := insertAt G false (board w) 0 (base,0)
  let b := insertAt G false (board w) 0 (base,base)
  have p : a∈fiber G false (board w) 0 := section_low _ _ (zero_base w)
  have q : b∈fiber G false (board w) 0 := (section_top (base_high G) w false).1
  have l : (1/2:ℝ)∈Set.Icc (a 2) (b 2) := by
    change (1/2:ℝ)∈Set.Icc (0:ℝ) 1;norm_num
  obtain ⟨u,v,k⟩ := h.intermediate_value p q (continuous_apply 2).continuousOn l
  have s := (corners v).2.2.2.2 rfl
  change u 2=1/2 at k
  rw [k] at s;norm_num at s

theorem where_only (G : Graph) (w : W) (y : Space) : exception G w y ↔ y=0 := by
  constructor
  · intro t
    by_contra e
    haveI := ordinary G false t.1 (.inr e)
    exact t.2 (isConnected_iff_connectedSpace.mpr inferInstance)
  rintro rfl
  exact ⟨zero_base _,fun h => apart _ _ h.2⟩

theorem geometry (G : Graph) (w : W) :
    (∃! y, exception G w y) ∧
    (∀ y∈cube (Elevator.Middle.expand (board w)), ContractibleSpace ↥(fiber G true (board w) y)) ∧
    ContractibleSpace ↥(lower G false w 0) ∧
    (∀ d, Nonempty (↥(top G d (board w)) ≃ₕ ↥(simplex G))) := by
  exact ⟨⟨0,(where_only _ _ _).mpr rfl,fun _ h => (where_only _ _ _).mp h⟩,
    fun y t => ordinary _ _ t (.inl rfl),contract _ _ (zero_base _),fun d => ⟨realization _ _ _⟩⟩

end
end KnotRoundTrip.Next.Flags
