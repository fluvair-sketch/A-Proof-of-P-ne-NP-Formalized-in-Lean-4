import CubeHeadNames

/-! The first required semantic test is present in every minimal core,
even though no literal name of it is mandatory. The same one-candidate
witness works on all cores after deleting their representative. -/
namespace KnotRoundTrip.Next.Saturation.Head
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own FinalWeave.Cube Feedback.Native Aliases Drop
open scoped Classical
noncomputable section
variable {j pad : ℕ} {M : TM j} {x y z : W} {S T : Finset W}
variable {C : RawCircuit} {q : Polynomial ℕ}

def sole (M : TM j) (pad : ℕ) (C : RawCircuit) :=
  Bare.original M pad C ∧ ∀ r, ¬demand (Shore.page M pad) C.encode r ↔ home M pad r

theorem exact_class (single : sole M pad C) (a : home M pad x) :
    home M pad y ↔ eqRow (Shore.page M pad) x y := by
  refine ⟨same a,fun e => (single.2 _).mp ?_⟩
  exact mt (e.2 _).mp ((single.2 _).mpr a)

theorem unique (single : sole M pad C) (g : Core (Shore.page M pad) T) :
    ∃! x, x∈T ∧ home M pad x := by
  have some : ∃ x∈T, home M pad x := by
    by_contra! no
    apply g.whole
    exact ⟨C.encode,single.1.2,fun r h => Classical.byContradiction fun v =>
      no r (Finset.mem_toList.mp h) ((single.2 _).mp v)⟩
  obtain ⟨x,h,u⟩ := some
  exact ⟨x,⟨h,u⟩,fun y v => not_both g (same v.2 u) v.1 h⟩

theorem many (single : sole M pad C) (g : Core (Shore.page M pad) T) :
    let p := Shore.page M pad
    ∃ E : Finset W, E.card=2^(5*(2*p.length+3)) ∧ (∀ x∈E, home M pad x) ∧
      ∀ x∈E, ∃ V, Core p V ∧ V.card=T.card ∧ x∈V ∧
        agrees p C.encode (V.erase x).toList := by
  obtain ⟨x,⟨m,a⟩,_⟩ := unique single g
  obtain ⟨D,h,v⟩ := group (spelling a).1
  have dom : Shore.page M pad∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  rw [clock_width dom] at h
  refine ⟨D,h,fun y w => (exact_class single a).mpr (v y w),fun y w => ?_⟩
  obtain ⟨off,core⟩ := Aliases.change g m (v y w)
  refine ⟨_,core,by rw [Finset.card_insert_of_notMem off,Finset.card_erase_add_one m],
    Finset.mem_insert_self ..,single.1.2,fun r hr => ?_⟩
  rw [Finset.erase_insert off] at hr
  obtain ⟨ne,inT⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hr)
  exact Classical.byContradiction fun b => ne (not_both g
    (same ((single.2 r).mp b) a) inT m)

theorem class_gate (single : sole M pad C) (g : Core (Shore.page M pad) T)
    (h : Contract q) :
    let p := Shore.page M pad
    ∃ x∈T, home M pad x ∧ x∉Cube.forcedSet p ∧
      (∀ S : Finset W, restrictTo p C.encode S =
          normal (decide (∃ y∈S, eqRow p x y))) ∧
      (∀ R, Crossing.contest R → eqRow p x (defend R p C.encode)) ∧
      (∀ V, Core p V → ∃! y, y∈V ∧ eqRow p x y) ∧
      output (restrictTo p C.encode (Cube.forcedSet p))=1 ∧
      output (folded q p C.encode)=0xd93 := by
  let p := Shore.page M pad
  have dom : p∈Shore.dom := PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  obtain ⟨x,⟨m,a⟩,_⟩ := unique single g
  have outside (z : W) (e : home M pad z) : z∉Cube.forcedSet p :=
    Cube.init_outside dom (negative g) (spelling e).1
  refine ⟨x,m,a,outside _ a,fun S => ?_,fun R honest => ?_,fun V core => ?_,?_,
    (congrArg output (on_bad h (negative g) single.1.2)).trans words.2⟩
  · have test : ¬passAll p C.encode S ↔ ∃ y∈S, eqRow p x y := by
      unfold passAll
      push Not
      exact exists_congr fun y => and_congr Iff.rfl
        ((single.2 y).trans (exact_class single a))
    exact congrArg normal (decide_eq_decide.mpr test)
  · have bad : ¬ Coast.Good Shore.body Shore.width p C.encode :=
      fun full => (single.2 _).mpr a (full x (size a))
    exact (exact_class single a).mp ((single.2 _).mp (((honest p dom _).mp bad).2))
  · obtain ⟨y,⟨v,u⟩,only⟩ := unique single core
    exact ⟨y,⟨v,same a u⟩,fun z t => only z ⟨t.1,(exact_class single a).mpr t.2⟩⟩
  · have hit : agrees p C.encode (Cube.forcedSet p).toList := by
      refine ⟨single.1.2,fun r m => Classical.byContradiction fun b => ?_⟩
      exact outside _ ((single.2 r).mp b) (Finset.mem_toList.mp m)
    exact (congrArg output (from_code hit)).trans words.1

end
end KnotRoundTrip.Next.Saturation.Head
