import VLFibreReplay

/-!
Two different implications. A fixed finite tag never gives a lossless
uniform correspondence. With the original word available as side data
the uniform problem is exactly the ordinary selection problem. Both
facts hold for the same complexity classes as in the main project.
-/
namespace VerifierLift.Fibre
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)

def WithOriginal :=
  ∃ u ∈ FP, ∀ x, Range.Copy x (pairFst (u x)) ∧ pairSnd (u x) = x

theorem with_original_iff : WithOriginal ↔ P = NP := by
  rw [← Range.uniform_iff]
  constructor
  · rintro ⟨u,fp,ok⟩
    exact ⟨_,mem_FP_comp fp pairFst_mem_FP,fun x => (ok x).1⟩
  · rintro ⟨g,fp,ok⟩
    exact ⟨_,mem_FP_pair fp id_mem_FP,fun x => by simp [ok x]⟩

theorem impossible_finite {Y : Type} [Fintype Y] (f : Word → Word)
    (ok : ∀ x, Range.Copy x (f x)) (aux : Word → Y) (back : Word → Y → Word) :
    ∀ B, ∃ x : Word, B < x.length ∧ ThreeSAT.Witness x (alternating x) ∧
      back (f x) (aux x) ≠ x := by
  intro B
  obtain ⟨x,y,gt,size,ne,_,_,e,l,tx,ty,_⟩ := limit f ok aux B
  by_cases found : back (f x) (aux x) = x
  · refine ⟨y,by omega,ty,fun k => ne ?_⟩
    exact found.symm.trans ((congrArg₂ back e l).trans k)
  · exact ⟨x,gt,tx,found⟩

theorem same_tensor {m : ℕ} {x y : Word} (hx : x ∈ sourceSet m)
    (hy : y ∈ sourceSet m) :
    Range.atLength (len m) ThreeSAT.Witness x =
      Range.atLength (len m) ThreeSAT.Witness y := by
  refine congrArg tensor (funext fun w => propext ?_)
  exact (hx.2 _).trans (hy.2 _).symm

theorem summary {m : ℕ} (big : 41 ≤ m) (odd : m%2=1) :
    (sourceSet m).ncard = (m+1).factorial * 3^m ∧
    (targetSet m).ncard = (m+1).factorial ∧
    (∀ b, Reversible m b ↔ 3^m ≤ 2^b) ∧ alternating ∈ FP ∧
    (∀ x ∈ sourceSet m, ThreeSAT.Witness x (alternating x)) ∧
    (∀ x ∈ sourceSet m, ∀ y, Range.Copy x y ↔ y ∈ targetSet m) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ¬ WithOriginal) :=
  ⟨(multiplicities big odd).1,(multiplicities big odd).2,fun _ => iff_bits big odd,
   alternating_fp,fun _ h => solves h,fun _ h _ => copy_class h,
   BarrierRoundTrip.Positive.Lap.r1_strength.trans (not_congr with_original_iff.symm)⟩

end
end VerifierLift.Fibre
