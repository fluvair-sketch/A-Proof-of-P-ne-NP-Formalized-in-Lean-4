import ReplayLift
import LapClosure

/-!
For a source x the legal addresses are the finite words of length at
most |x|+1. A single polynomial-time verifier, without a decision oracle,
returns the bit selecting the entire candidate slice. Finding one slice
which preserves the optimum on every input is another matter.
-/
namespace VerifierLift.Source
noncomputable section
open Complexity PNP
open Complexity.SAT.ThreeSAT (Witness language mem_language_iff_witness witness_length_le)
open BarrierRoundTrip
open scoped Classical
abbrev Word := List Bool
abbrev Domain (x : Word) := ↥(keySet (x.length+1) (fun _ => True))
def verify (x : Word) (w : Domain x) := Witness x w.val
def allSlices (x : Word) := tensor (verify x)
def selected (f : Word → Word) (x : Word) := tensor (fun _ : Unit => Witness x (f x))

theorem live (x : Word) : (∃ w, verify x w) ↔ x ∈ language := by
  rw [mem_language_iff_witness]
  exact ⟨fun ⟨w,h⟩ => ⟨w.val,h⟩,
    fun ⟨w,h⟩ => ⟨⟨w,mem_keySet.mpr ⟨witness_length_le x w h,trivial⟩⟩,h⟩⟩

/-- One P language selects the full matrix on every legally addressed
slice. The two auxiliary labels are constant. No test of existence here. -/
theorem slice_reader :
    ∃ L ∈ P, ∀ x (w : Domain x), allSlices x (.inr w) =
      if pair x w.val ∈ L then swapM (Fin 17) Unit else 1 := by
  refine ⟨pairLang Witness,SAT.ThreeSAT.pairLang_witness_mem_P,fun x w => ?_⟩
  by_cases h : Witness x w.val <;> simp [allSlices,tensor,verify,mem_pairLang_pair,h]

theorem active_bit (x : Word) (w : Domain x) :
    allSlices x (.inr w) (.inr ((),false)) (.inr ((),true)) =
    if Witness x w.val then 1 else 0 := by
  by_cases h : Witness x w.val <;>
    simp [allSlices,tensor,verify,h,swapM,exchange]

theorem value (x : Word) :
    optimum (verify x) = if x ∈ language then 20 else 19 := by
  rw [optimum,flag,live]
  split <;> rfl

theorem selected_value (f : Word → Word) (x : Word) :
    optimum (fun _ : Unit => Witness x (f x)) =
      if Witness x (f x) then 20 else 19 := by
  rw [optimum,flag,show (∃ _ : Unit, Witness x (f x)) ↔ Witness x (f x) from
    ⟨fun ⟨_,h⟩ => h,fun h => ⟨(),h⟩⟩]
  split <;> rfl

def expensive (q : ℕ) : Language := {x | ∀ k, Pay (allSlices x) q k → 20*q ≤ k}

theorem threshold {q : ℕ} (hq : 15 ≤ q) : expensive q = language := by
  ext x
  have opt := exact_price (verify x) hq
  rw [value] at opt
  constructor
  · intro high
    by_contra no
    rw [ite_eq_right no] at opt
    have := high _ opt.1
    omega
  · intro yes k pay
    rw [ite_eq_left yes,Nat.mul_comm q] at opt
    exact opt.2 pay

theorem complexity {q : ℕ} (hq : 15 ≤ q) :
    NPComplete (expensive q) ∧ (expensive q ∈ P ↔ P = NP) := by
  rw [threshold hq]
  exact ⟨SAT.ThreeSAT.NPComplete_language,SAT.ThreeSAT.NPComplete_language.mem_P_iff_P_eq_NP⟩

/-- The program sees the whole source word, not just a value oracle. A bad
answer is harmless on negative inputs. On positives it loses exactly q. -/
def Preserves (f : Word → Word) (q : ℕ) := ∀ x, ∃ k,
  IsLeast {n | Pay (allSlices x) q n} k ∧ IsLeast {n | Pay (selected f x) q n} k

theorem preserves_iff (f : Word → Word) {q : ℕ} (hq : 15 ≤ q) :
    Preserves f q ↔ ∀ x, x ∈ language → Witness x (f x) := by
  have both (x) :
      IsLeast {n | Pay (allSlices x) q n} (q*(if x ∈ language then 20 else 19)) ∧
      IsLeast {n | Pay (selected f x) q n} (q*(if Witness x (f x) then 20 else 19)) := by
    rw [← value,← selected_value]
    exact ⟨exact_price _ hq,exact_price _ hq⟩
  constructor
  · intro keep x hx
    obtain ⟨k,a,b⟩ := keep x
    have eq := ((both x).1.unique a).trans (b.unique (both x).2)
    by_contra fail
    rw [ite_eq_left hx,ite_eq_right fail] at eq
    omega
  · intro solves x
    have e : x ∈ language ↔ Witness x (f x) :=
      ⟨solves x, fun hw => (mem_language_iff_witness x).mpr ⟨_,hw⟩⟩
    exact ⟨_,(both x).1,by rw [e]; exact (both x).2⟩

theorem selector {q : ℕ} (hq : 15 ≤ q) :
    (∃ f ∈ FP, Preserves f q) ↔ P = NP := by
  constructor
  · rintro ⟨f,fp,works⟩
    have test : FPPred (fun z => z ∈ pairLang Witness) :=
      exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P
    apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    apply (test.comp (mem_FP_pair id_mem_FP fp)).of_iff
    intro x
    rw [mem_pairLang_pair]
    exact ⟨fun h => (mem_language_iff_witness x).mpr ⟨_,h⟩,
      (preserves_iff f hq).mp works x⟩
  · intro eq
    obtain ⟨g,fg,best⟩ := Boundary.selector_iff.mpr eq
    have fp : Shores.payload ∘ g ∈ FP := by
      have h := mem_FP_comp (drop_mem_FP fg (UnaryFn.const 1)) pairFst_mem_FP
      exact h
    exact ⟨_,fp,(preserves_iff _ hq).mpr fun x yes =>
      (Thread.answer ((Boundary.one_word _ _).mp (best x))).2.mpr yes⟩

/-- R1, relabelled in terms of losing exactly one slot. This equivalence
does not assert either side. -/
theorem strength {q : ℕ} (hq : 15 ≤ q) :
    ArithmeticTransfer.SourceTransfer ↔
    ∀ f ∈ FP, ∃ x, optimum (verify x) = 20 ∧
      optimum (fun _ : Unit => Witness x (f x)) = 19 := by
  rw [Positive.Lap.r1_strength,Ne,← selector hq]
  simp only [not_exists,not_and,preserves_iff _ hq,not_forall,value,selected_value]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro _
  apply exists_congr
  intro x
  by_cases h : x ∈ language <;> by_cases e : Witness x (f x) <;> simp [h,e]

/-- What an actual supply gives to this construction. For every source
and scale one fixed polynomial program preserves the full three-port
optimum. The corresponding *original* replay always attains equality. -/
theorem from_supply (src : Weaving.Supply) :
    ∃ f ∈ FP, (∀ q ≥ 15, Preserves f q) ∧
      ∀ x (n : ℕ) (s : Books.Size (3*n)), ∃ u : ArithmeticTransfer.Joint src n,
        u.run.F = 0 ∧ u.run.Zhat = 1 - Books.kept s (Witness x (f x)) ∧
        ∀ q, u.precise q ∧
          u.first.price q = q*(2^(3*n) - (if x ∈ language then 0 else 2*s.h)) ∧
          u.second.price q = q*(if x ∈ language then 0 else 2*s.h) ∧
          u.charge q = q*2^(3*n) := by
  have eq : P = NP := by
    by_contra sep
    exact (ArithmeticTransfer.source_iff_no_supply.mp (Positive.Lap.r1_strength.mpr sep)) ⟨src⟩
  obtain ⟨f,fp,keep⟩ := (selector (q:=15) le_rfl).mpr eq
  have solve := (preserves_iff f le_rfl).mp keep
  refine ⟨f,fp,fun q hq => (preserves_iff _ hq).mpr solve,fun x n s => ?_⟩
  have truth : Witness x (f x) ↔ x ∈ language :=
    ⟨fun h => (mem_language_iff_witness x).mpr ⟨_,h⟩,solve x⟩
  obtain ⟨u,F,Z,charges⟩ := Books.attach src s (Witness x (f x))
  refine ⟨u,F,Z,?_⟩
  simpa only [Books.lost,truth] using charges

end
end VerifierLift.Source
