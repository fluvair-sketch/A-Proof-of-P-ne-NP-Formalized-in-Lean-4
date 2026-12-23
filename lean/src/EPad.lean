import EGood
import FixedHardness

/-! Padding with actual exact-3 tautologies. No witness is used to
compute the padding. The exponent and floor are fixed *before*
applying the NP-hardness reduction. -/
namespace KnotRoundTrip.Next.Edge
open Complexity Complexity.SAT
open PNP.TriangleSimulation (Probe)
open VerifierLift.Control (prefixCode label joined prefix_fp total_len clipped witness_iff)
open scoped Classical
noncomputable section
variable (k B : ℕ)

def tags (u : W) := List.replicate (B+(u.length+1)^k) false
def lengthen (u : W) := prefixCode (tags k B u) ++ u
def instanceOf (z : W) := lengthen k B (ThreeSAT.reduction z)

theorem quick : instanceOf k B∈FP := by
  have len := (UnaryFn.const B).add
    (((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)).pow_const k)
  exact mem_FP_comp ThreeSAT.reduction_mem_FP
    (Cobham.appendFn_mem_FP (mem_FP_comp (len.replicate_mem_FP false) prefix_fp) id_mem_FP)

theorem reduction (z : W) : z∈SAT.language ↔ instanceOf k B z∈ThreeSAT.language := by
  have red : z∈SAT.language ↔ ThreeSAT.reduction z∈ThreeSAT.language :=
    ThreeSAT.mem_language_iff_reduction_mem z
  obtain ⟨φ,e,legal⟩ := BarrierRoundTrip.Lift.canonical z
  rw [red,instanceOf,e,lengthen,← joined]
  rw [ThreeSAT.mem_language_iff_witness,ThreeSAT.mem_language_iff_witness]
  constructor
  · rintro ⟨w,h⟩
    have l := ThreeSAT.witness_length_le _ _ h
    exact ⟨w,(clipped legal _ _ (by rw [total_len];omega)).mpr
      (by rw [List.take_of_length_le l];exact h)⟩
  rintro ⟨w,h⟩
  exact ⟨_,(clipped legal _ w (ThreeSAT.witness_length_le _ _ h)).mp h⟩

theorem short {z : W} (yes : z∈SAT.language) :
    let x := instanceOf k B z
    B≤x.length ∧ ∃ w, ThreeSAT.Witness x w ∧ w.length^k≤x.length ∧
      w.length≤(ThreeSAT.reduction z).length+1 := by
  have y : ThreeSAT.reduction z∈ThreeSAT.language :=
    (ThreeSAT.mem_language_iff_reduction_mem z).mp yes
  obtain ⟨φ,e,legal⟩ := BarrierRoundTrip.Lift.canonical z
  obtain ⟨w,hw⟩ := (ThreeSAT.mem_language_iff_witness _).mp y
  rw [e] at hw
  have l := ThreeSAT.witness_length_le _ _ hw
  have p := Nat.pow_le_pow_left l k
  dsimp only
  rw [instanceOf,lengthen,e,← joined]
  refine ⟨?_,w,?_,?_,l⟩
  · rw [total_len,tags,List.length_replicate];omega
  · exact (clipped legal _ w (by rw [total_len];omega)).mpr
      (by rw [List.take_of_length_le l];exact hw)
  rw [total_len,tags,List.length_replicate];omega

/-- Any one-sided, polynomial-time rule. No closure property assumed. -/
theorem missing (sep : P≠NP) (R : W → Prop) (fp : FPPred R)
    (safe : ∀ x, R x → x∈ThreeSAT.language) :
    ∃ z∈SAT.language, ¬R (instanceOf k B z) := by
  by_contra! all
  apply sep
  apply SAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  exact (fp.comp (quick k B)).of_iff fun z =>
    ⟨fun h => (reduction k B z).mpr (safe _ h),all z⟩

theorem union (p : Finset Probe) (h : ∀ c∈p, Good c) :
    FPPred (fun x => ∃ c∈p, Y c x []) := by
  induction p using Finset.induction_on with
  | empty => exact (FPPred.const False).of_iff fun _ => by simp
  | insert i p _ ih =>
    have e := ih fun c m => h c (Finset.mem_insert_of_mem m)
    exact ((start_read i (h _ (Finset.mem_insert_self ..)).clock).or e).of_iff fun _ => by simp

theorem all_miss (sep : P≠NP) (p : Finset Probe) (h : ∀ c∈p, Good c) :
    ∃ x w, B≤x.length ∧ ThreeSAT.Witness x w ∧ w.length^k≤x.length ∧
      ∀ c∈p, ¬Y c x [] := by
  obtain ⟨z,v,no⟩ := missing k B sep _ (union p h) (by
    rintro y ⟨c,m,t⟩;exact sound (h _ m) t)
  obtain ⟨l,w,hit,s,_⟩ := short k B v
  exact ⟨_,w,l,hit,s,fun c m y => no ⟨c,m,y⟩⟩
end
end KnotRoundTrip.Next.Edge
