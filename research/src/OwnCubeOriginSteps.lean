import OwnCubeOriginCombined

/-! Representatives bought in a single core. Adding any subset
as permanent tests translates both capacities exactly. All
disjointness statements are about failures on the full domain. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

variable {p : Bits} {B U V T : Finset Bits} {I : Type} {g label : I → Bits} {k : ℕ}

def Reps (p : Bits) (B U : Finset Bits) :=
  ∀ r∈U, ∃ c, Observation.Step p B r c ∧ ∀ z∈U, z≠r → demand p c z

theorem Reps.block (h : Reps p B U) (part : V⊆U) (k : ℕ) :
    (Observation.All p B (V.card+k) ↔ Observation.All p (B∪V) k) ∧
    (Observation.Pack p B (V.card+k) ↔ Observation.Pack p (B∪V) k) := by
  induction V using Finset.induction_on generalizing k with
  | empty => simp
  | @insert r V out ih =>
    obtain ⟨c,s,other⟩ := h r (part (Finset.mem_insert_self ..))
    have sub : V⊆U := (Finset.subset_insert ..).trans part
    have current : Observation.Step p (B∪V) r c := by
      refine ⟨s.width,⟨s.base.1,fun z m => ?_⟩,fun d yes => s.separate d
        (Observation.restriction (Finset.insert_subset_insert _ Finset.subset_union_left) yes)⟩
      rcases Finset.mem_union.mp m with past|new
      · exact s.base.2 _ past
      exact other z (sub new) (fun e => out (e ▸ new))
    obtain ⟨one,two⟩ := ih sub (k+1)
    rw [Finset.card_insert_of_notMem out,show V.card+1+k=V.card+(k+1) by omega,
      Finset.union_insert]
    exact ⟨one.trans (current.all _),two.trans (current.pack _)⟩

theorem Reps.shift (h : Reps p B U) (part : V⊆U) (k : ℕ) :
    Gap p B (V.card+k) ↔ Gap p (B∪V) k := by
  rw [Gap,Gap,(h.block part k).1,Nat.add_assoc,(h.block part (k+1)).2]

theorem Reps.all_paid (h : Reps p B U) : Observation.Pack p B U.card := by
  apply (h.block (Finset.Subset.refl _) 0).2.mpr
  exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩

theorem Reps.no_gap (h : Reps p B U) (low : k≤U.card) : ¬Gap p B k := by
  obtain ⟨V,sub,size⟩ := Finset.exists_subset_card_eq low
  rw [←size]
  exact fun gap => no_zero ((h.shift sub 0).mp gap)

theorem Reps.optimal (h : Reps p B U) (core : Core p T) (low : k<U.card) :
    (∃ f : Fin (k+1) → Bits, Observation.Book p B k f) ∧
    ∀ (J : Type) [Fintype J] (f : J → Bits), Observation.Book p B k f → k<Fintype.card J :=
  ⟨(pack_iff core).mp (h.all_paid.restrict low),fun _ _ _ a => a.bound core⟩

variable [Fintype I]
def availableRows (p : Bits) (B : Finset Bits) (label : I → Bits) :=
  (forcedSet p \ B) ∪ Finset.univ.image label

theorem selected (h : Classes p g) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (core : Core p T) (choose : Selected p g T label) (fixed : B⊆forcedSet p) :
    let U := availableRows p B label
    U⊆T \ B ∧ U.card+B.card=(forcedSet p).card+Fintype.card I ∧ Reps p B U := by
  have here (i) : label i∈T ∧ label i∈misses p (g i) := by
    rw [←Finset.mem_inter,choose.2]
    exact Finset.mem_singleton_self _
  have reserved (i) : label i∉forcedSet p :=
    Finset.disjoint_left.mp (h.outside valid no i) (here i).2
  let V := Finset.univ.image label
  have inside : V⊆T := by
    intro z m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact (here i).1
  have extra : Disjoint V (forcedSet p) := by
    apply Finset.disjoint_left.mpr
    intro z m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact reserved i
  have inc : availableRows p B label ⊆ T \ B := by
    apply Finset.union_subset
    · exact fun _ m => Finset.mem_sdiff.mpr ⟨all_cores core (Finset.mem_sdiff.mp m).1,
        (Finset.mem_sdiff.mp m).2⟩
    exact fun _ m => Finset.mem_sdiff.mpr ⟨inside m,fun b =>
      Finset.disjoint_left.mp extra m (fixed b)⟩
  refine ⟨inc,?_,fun r mem => ?_⟩
  · have dis : Disjoint (forcedSet p \ B) V := Disjoint.mono_left Finset.sdiff_subset extra.symm
    change ((forcedSet p \ B) ∪ V).card+B.card=_
    rw [Finset.card_union_of_disjoint dis,show V.card=Fintype.card I by
      rw [show V=Finset.univ.image label from rfl,Finset.card_image_of_injective _ choose.1,
        Finset.card_univ]]
    have sz := Finset.card_sdiff_add_card_eq_card fixed
    omega
  have typed := fixed.trans (forced_checks p)
  rcases Finset.mem_union.mp mem with old|new
  · obtain ⟨req,off⟩ := Finset.mem_sdiff.mp old
    obtain ⟨c,f⟩ := (mandatory_iff valid no).mp (member.mp req)
    exact ⟨c,of_fault typed off f,fun z _ ne => (f.pass valid z).mpr ne⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp new
  have base := (clear_rows typed (h.fee i)).mpr (Disjoint.mono_right fixed (h.outside valid no i))
  have w := checks.mpr (core.typed _ (here i).1)
  refine ⟨g i,Turn.conditional_step w base (h.equal _ _ (here i).2),fun z m diff => ?_⟩
  have a := (Finset.mem_sdiff.mp (inc m)).1
  by_contra fail
  have caught : z∈T∩misses p (g i) := Finset.mem_inter.mpr ⟨a,missed.mpr ⟨core.typed _ a,fail⟩⟩
  rw [choose.2,Finset.mem_singleton] at caught
  exact diff caught

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Reps.block
#print axioms CoastlineQ.Own.Cube.OriginCut.Reps.shift
#print axioms CoastlineQ.Own.Cube.OriginCut.Reps.optimal
#print axioms CoastlineQ.Own.Cube.OriginCut.selected
