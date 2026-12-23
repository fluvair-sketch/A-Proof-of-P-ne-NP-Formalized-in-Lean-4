import CubeKStack
import OwnCubeAliases

/-! The all-negative physical guard has no failures on the intersection
of the minimal cores. Nevertheless each whole core forces the same
off-diagonal cell. Even simultaneous avoidance of many literal answers
does not remove it. -/
namespace KnotRoundTrip.Next.Saturation.Drop
open Complexity Complexity.TM Complexity.CircuitCode CoastlineQ.Own
open FinalWeave.Cube FinalWeave.Kernel Feedback.Native
open Aliases
open scoped Classical
noncomputable section
variable {q : Polynomial ℕ} {p c y : W} {S T : Finset W}
variable {j pad : ℕ} {M : TM j} {B : RawCircuit}

theorem rise (h : Contract q) (g : Core p T) (sub : S⊆T)
    (paid : agrees p c S.toList) :
    S ⊂ T ∧ (∃ y∈T, y∉S ∧ ¬demand p c y) ∧
    restrictTo p c S=normal false ∧
    restrictTo p c T = overlay (restrictTo p c S) (pulse (Weave.OddCube.origin,BarrierRoundTrip.KernelNormal.extra)) ∧
    restrictTo p c T=folded q p c ∧
    output (restrictTo p c S)=1 ∧ output (folded q p c)=0xd93 := by
  have e := from_code paid
  have k := whole g paid.1
  have d := on_bad h (negative g) paid.1
  refine ⟨⟨sub,fun y => g.whole (subface y ⟨c,paid⟩)⟩,?_,e,by rw [e,k,exactly_one],
    k.trans d.symm,by rw [e];exact words.1,by rw [d];exact words.2⟩
  by_contra! avoid
  refine g.whole ⟨c,paid.1,fun z m => ?_⟩
  by_cases seen : z∈S
  · exact paid.2 _ (Finset.mem_toList.mpr seen)
  exact avoid z (Finset.mem_toList.mp m) seen

theorem cold (h : Contract q) (g : Core (Shore.page M pad) T)
    (low : B.encode.length≤(Shore.page M pad).length^3)
    (off : Bare.Controls (Select.packet M pad) (fun _ => False) B) :
    let p := Shore.page M pad
    let U := Cube.forcedSet p
    U ⊂ T ∧ output (restrictTo p B.encode U)=1 ∧
      restrictTo p B.encode T=folded q p B.encode ∧
      output (folded q p B.encode)=0xd93 ∧
      ∃ r∈T, r∉U ∧ init p r ∧ ¬demand p B.encode r := by
  have ok := Cube.cold_agrees M pad (negative g) low off
  obtain ⟨u,⟨r,inside,out,miss⟩,_,_,eq,one,fail⟩ := rise h g (Cube.all_cores g) ok
  exact ⟨u,one,eq,fail,r,inside,out,cold_failure off miss,miss⟩

theorem many_readers (h : Contract q) (g : Core (Shore.page M pad) T)
    (low : B.encode.length≤(Shore.page M pad).length^3)
    (off : Bare.Controls (Select.packet M pad) (fun _ => False) B)
    (R : Finset (W → W)) (honest : ∀ r∈R, Crossing.contest r)
    (few : R.card<2^(5*(2*(Shore.page M pad).length+3))) :
    let p := Shore.page M pad
    ∃ f : W → W, faithful p f ∧ (∀ x, f (f x)=f x) ∧
      Core p (T.image f) ∧ (T.image f).card=T.card ∧
      (∀ S c, restrictTo p c (Finset.image f S)=restrictTo p c S) ∧
      (∀ r∈R, defend r p B.encode∉T.image f ∧
        physical p B.encode (defend r p B.encode)=restrictTo p B.encode (T.image f)) ∧
      output (restrictTo p B.encode (T.image f))=0xd93 := by
  let x := Shore.page M pad
  have dom : x∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  let D := R.image (fun r => defend r x B.encode)
  have tagged (y) (e : y∈D) : init x y := by
    obtain ⟨r,s,rfl⟩ := Finset.mem_image.mp e
    have fail : ¬Coast.Good Shore.body Shore.width x B.encode :=
      fun v => negative g ((Shore.original _).mpr ⟨dom,_,low,v⟩)
    exact cold_failure off (((honest r s) x dom _).mp fail).2
  have small : D.card<2^(5*clock x) := by
    rw [clock_width dom];exact lt_of_le_of_lt Finset.card_image_le few
  obtain ⟨f,law,_,idem,out⟩ := avoid D tagged small
  obtain ⟨core,sz⟩ := map_core law g
  have eq := whole core low
  refine ⟨f,law,idem,core,sz,normalize law,fun r mem => ⟨?_,?_⟩,
    (congrArg output eq).trans words.2⟩
  · intro v
    obtain ⟨s,_,k⟩ := Finset.mem_image.mp v
    exact out s (k.symm ▸ Finset.mem_image_of_mem _ mem)
  exact (project_row h (honest r mem) x _).symm.trans ((on_bad h (negative g) low).trans eq.symm)

end
end KnotRoundTrip.Next.Saturation.Drop

