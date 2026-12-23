import CTwist
import VLCrossLimit
import KnotProbeAudit

/-! The best-address test gives a sound rule on every input. The fixed
upper-envelope family already achieves C=1 at every address. -/
namespace KnotRoundTrip.Next.Physical
open Complexity BarrierRoundTrip
open Plain Thread
open Stars (W)
open Control
open scoped Classical
noncomputable section

def choose (x a : W) := if x ∈ bright then decide (a=cap x) else true

theorem visible : Public choose := by
  have b : FPPred (fun z => pairFst z ∈ bright) :=
    Thread.candidate_fp (x:=pairFst) (a:=cap ∘ pairFst) pairFst_mem_FP
      (mem_FP_comp pairFst_mem_FP cap_fp)
  have e := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP cap_fp)
  apply (b.not.or e).of_iff
  intro z
  unfold choose
  by_cases h : pairFst z ∈ bright <;> simp [h]

theorem aligned {x y : W} (b : Built x y) (h : x ∈ bright) :
    matching x y (choose x) := by
  intro a _
  rw [choose,ite_eq_left h,marked]
  exact decide_eq_decide.mpr (Thread.singleton b ((missing b _).mpr (win h)) _).symm

theorem safe {x y : W} (b : Built x y) : sound x y (choose x) := by
  by_cases h : x ∈ bright
  · exact ((tight b _).mpr (aligned b h)).1
  · intro a _ e
    simp [choose,h] at e

theorem once {x y : W} (b : Built x y) (h : x ∈ bright) :
    price x y (choose x)=1 ∧
    Turn.outgoing x (choose x)=1 ∧ Turn.incoming x y (choose x)=0 ∧
    weight y (cap x)=1 := by
  have t := ((tight b _).mpr (aligned b h)).2
  have l := Turn.telescope b (choose x)
  have r := Turn.variation b (safe b)
  have w := (win h).1.1
  have a := numeric b ((missing b _).mpr (win h)) (allowed.mpr w)
  exact ⟨t,by omega,by omega,by simpa using a⟩

theorem unbounded :
    ∃ g ∈ FP, (∀ x, Built x (g x)) ∧ Public choose ∧
      (∀ x, sound x (g x) (choose x)) ∧
      ∀ n, ∃ x : W, x.length=14*n ∧ x ∈ bright ∧
        price x (g x) (choose x)=1 ∧ weight (g x) (cap x)=1 ∧
        (∀ a, a ∈ ports x → choose x a=marked (g x) a) := by
  obtain ⟨g,fp,ok⟩ := Thread.build
  refine ⟨g,fp,ok,visible,fun x => safe (ok x),fun n => ?_⟩
  obtain ⟨h,sz⟩ := examples n
  obtain ⟨one,_,_,unit⟩ := once (ok _) h
  exact ⟨_,sz,h,one,unit,aligned (ok _) h⟩

/-- For *every* source the prover may take the exact middle.
No computational restriction is used here. -/
theorem external {x y : W} (b : Built x y) :
    sound x y (marked y) ∧ price x y (marked y)=1 :=
  (tight b _).mpr fun _ _ => rfl

/-- The correct quantifier for >=3 does not pin the trefoil itself.
This is linked to the original, unrestricted single-probe criterion. -/
theorem boundary {g : W → W} (fg : g∈FP) (ok : ∀ x, Built x (g x)) :
    ((∀ d, Public d → (∀ x, sound x (g x) (d x)) → ∃ x, 3≤price x (g x) (d x)) ↔
        PNP.ArithmeticTransfer.SourceTransfer) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ∀ c : PNP.TriangleSimulation.Probe,
      VerifierLift.Cross.Full c → VerifierLift.Single.conflict c) ∧
    (P≠NP ↔ ∀ B, ∃ m≥B, 0<m ∧ ∃ L, VerifierLift.Single.High m m L) :=
  ⟨(separate fg ok).trans Positive.Lap.r1_strength.symm,
   VerifierLift.Cross.cutoff.2.2.1,VerifierLift.Single.equivalent.2.1⟩

end
end KnotRoundTrip.Next.Physical
