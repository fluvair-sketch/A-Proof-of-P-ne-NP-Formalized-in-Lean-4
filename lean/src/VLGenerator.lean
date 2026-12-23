import VLAllScales

/-!
A single optimal factor format on both sides. Each coefficient on the
source leg is exactly one test of the corresponding prescribed sample.
The entire synthesis leg is shared, regardless of the source verifier.
-/
namespace VerifierLift.Zeta
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Tables (Index)
open DefectTensor (Axis)
abbrev Verifier := Source.Word → Source.Word → Prop
variable {L : ℕ}

def synthPort (a : Key L) : Choice (Index L) → ℝ
  | .inl _ => 0
  | .inr w => synth a w

def signal (V : Verifier) (a : Key L) (z : Axis L) :=
  bitOf V z (sample L a.val)

def generated (L : ℕ) (V : Verifier) : BatchT L :=
  ∑ a : Key L, pureT left right fun p => signal V a p.1 * synthPort a p.2

theorem one_query (L : ℕ) {V : Verifier} (h : V ∈ ({ThreeSAT.Witness,Range.R} : Set Verifier)) :
    Batch.panel L V = emptyPanel L + generated L V := by
  funext z
  rcases z with ⟨x,w|w⟩
  · have vanish : generated L V (x,.inl w) = 0 := by
      ext i j
      rw [generated,Finset.sum_apply,Matrix.sum_apply]
      simp [pureT,synthPort]
    rw [Pi.add_apply,vanish,add_zero]
    cases w <;> rfl
  · ext i j
    have entry : generated L V (x,.inr w) i j = left i * right j * bitOf V x w := by
      rw [generated,Finset.sum_apply,Matrix.sum_apply,for_either h x w,Finset.mul_sum]
      rfl
    rw [Pi.add_apply,Matrix.add_apply,entry]
    by_cases e : V (List.ofFn x) w.val
    · simp [Batch.panel,Range.atLength,emptyPanel,tensor,bitOf,e,direction,Matrix.vecMulVec_apply]
    · simp [Batch.panel,Range.atLength,emptyPanel,tensor,bitOf,e]

theorem format {q s : ℕ} (h : Enough L s q) (hq : 7 ≤ q)
    {V : Verifier} (which : V ∈ ({ThreeSAT.Witness,Range.R} : Set Verifier)) :
    Batch.Four (emptyPanel L) 19 ∧ Batch.Four (generated L V) (faces L).card ∧
    Batch.panel L V = emptyPanel L + generated L V ∧
    IsLeast {r | Batch.Four (Batch.panel L V) r} (dimension L) ∧
    Batch.Charged (Batch.panel L V) q (q*19) (q*(faces L).card) ∧
    ∀ a b, Batch.Charged (Batch.panel L V) q a b → q*dimension L ≤ a+b := by
  have hg := four_sum (signal V) (fun _ => left) (fun _ => right) (synthPort (L:=L))
  rw [Fintype.card_coe] at hg
  exact ⟨empty_four _,hg,one_query _ which,both h hq V which⟩

/-- It is the existence of an active sample, not a request for a
prescribed scalar, that restores the original completeness. -/
def activeLanguage : Language := {x | ∃ (L : ℕ) (z : Axis L) (a : Key L),
    List.ofFn z = x ∧ signal ThreeSAT.Witness a z = 1}

theorem active_language : activeLanguage = ThreeSAT.language := by
  ext x
  constructor
  · rintro ⟨L,z,a,rfl,yes⟩
    by_cases ok : ThreeSAT.Witness (List.ofFn z) (sample L a.val).val
    · exact (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,ok⟩
    · simp [signal,bitOf,ok] at yes
  · intro sat
    obtain ⟨z,e⟩ := Area.recode x (n:=x.length) rfl
    obtain ⟨a,ok⟩ := (any_sample z).mp (by rw [e];exact sat)
    exact ⟨_,z,a,e,by simp [signal,bitOf,ok]⟩

theorem unclosed :
    NPComplete activeLanguage ∧
      (PNP.ArithmeticTransfer.SourceTransfer ↔ activeLanguage ∉ P) := by
  rw [active_language]
  exact ⟨ThreeSAT.NPComplete_language,BarrierRoundTrip.Positive.Lap.r1_strength.trans
    (not_congr ThreeSAT.NPComplete_language.mem_P_iff_P_eq_NP.symm)⟩

end
end VerifierLift.Zeta
