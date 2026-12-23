import CubeLift

/-! The induced cycle persists on the union of a core with the entire
semantic name class. Every realization of the same core over different
binary representatives has the same projected K15 gate. -/
namespace KnotRoundTrip.Next.Saturation.Head
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own FinalWeave.Cube Feedback.Native Aliases Drop
open scoped Classical
noncomputable section
variable {j pad : ℕ} {M : TM j} {x y : W} {S T : Finset W}
variable {C : RawCircuit} {q : Polynomial ℕ}

def names (M : TM j) (pad : ℕ) :=
  (Coast.Native.words (Shore.width (Shore.page M pad))).filter (home M pad)
theorem mem : x∈names M pad ↔ home M pad x := by
  rw [names,Finset.mem_filter,Coast.Native.words_iff]
  exact ⟨And.right,fun u => ⟨size u,u⟩⟩

attribute [local irreducible] names
set_option maxHeartbeats 1000000
theorem coverage (solo : sole M pad C) (g : Core (Shore.page M pad) T) :
    let p := Shore.page M pad
    let D := names M pad
    (T∩D).card=1 ∧ 2^(5*(2*p.length+3))≤D.card ∧
    (T∪D).card+1=T.card+D.card ∧
    (∀ r∈D, r∉Cube.forcedSet p) := by
  obtain ⟨x,⟨e,u⟩,only⟩ := unique solo g
  obtain ⟨A,len,all,_⟩ := Head.many solo g
  have one : T∩names M pad={x} := by
    ext r
    rw [Finset.mem_inter,mem,Finset.mem_singleton]
    exact ⟨only _,fun h => h.symm ▸ And.intro e u⟩
  have dom : Shore.page M pad∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  refine ⟨by rw [one,Finset.card_singleton],len.symm.trans_le
    (Finset.card_le_card fun r k => mem.mpr (all r k)),?_,fun r k => ?_⟩
  · simpa only [one,Finset.card_singleton] using Finset.card_union_add_card_inter T (names M pad)
  exact Cube.init_outside dom (negative g) (spelling (mem.mp k)).1

theorem persists (solo : sole M pad C) (g : Core (Shore.page M pad) T)
    (wide : 2≤T.card) :
    Shore.H (Shore.page M pad) (T∪names M pad) (T.card-2) := by
  obtain ⟨x,⟨m,a⟩,_⟩ := unique solo g
  have dom : Shore.page M pad∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  apply Lift.extended dom g m wide Finset.subset_union_left
  intro y u out
  exact same a (mem.mp ((Finset.mem_union.mp u).resolve_left out))

theorem classify (solo : sole M pad C) (g : Core (Shore.page M pad) T)
    (m : x∈T) (a : home M pad x) (sub : S⊆T∪names M pad) :
    ¬fits (Shore.page M pad) S ↔
      T.erase x ⊆ S ∧ (S∩names M pad).Nonempty := by
  let p := Shore.page M pad
  constructor
  · intro no
    constructor
    · intro r w
      by_contra excluded
      obtain ⟨ne,k⟩ := Finset.mem_erase.mp w
      obtain ⟨c,l,good⟩ := g.face _ (Finset.erase_ssubset k)
      have atX : demand p c x := good _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨Ne.symm ne,m⟩))
      refine no ⟨c,l,fun y h => ?_⟩
      have e := Finset.mem_toList.mp h
      rcases Finset.mem_union.mp (sub e) with old|other
      · exact good _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨fun f => excluded (f ▸ e),old⟩))
      exact transfer a (mem.mp other) atX
    by_contra none
    refine no ⟨C.encode,solo.1.2,fun r h => Classical.byContradiction fun bad => ?_⟩
    exact none ⟨r,Finset.mem_inter.mpr ⟨Finset.mem_toList.mp h,mem.mpr ((solo.2 r).mp bad)⟩⟩
  rintro ⟨all,⟨r,l⟩⟩ hit
  obtain ⟨inS,u⟩ := Finset.mem_inter.mp l
  exact (Aliases.change g m (same a (mem.mp u))).2.whole
    (subface (Finset.insert_subset inS all) hit)

theorem gates (solo : sole M pad C) (g : Core (Shore.page M pad) T)
    (m : x∈T) (a : home M pad x) (sub : S⊆T∪names M pad) (h : Contract q) :
    faithfulAt q (Shore.page M pad) S ↔
      T.erase x ⊆ S ∧ (S∩names M pad).Nonempty :=
  (faithful_iff h (negative g) S).trans (classify solo g m a sub)

end
end KnotRoundTrip.Next.Saturation.Head
