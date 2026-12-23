import VLShadow
import VLPull

/-!
Uniformity is the missing issue. For every input a P-control image
exists preserving every ordered price pair. An FP procedure producing
the full slice copy on every legal input exists iff P = NP. Even the
weaker uniform task of preserving the price threshold on all words
already carries the same difficulty.
-/
namespace VerifierLift.Control
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word Domain)
variable {x y : Word} {q : ℕ}

theorem all_costs (h : matchesTable x y) :
    (∀ r, Width (tensor (feasible y)) r ↔ Width (Source.allSlices x) r) ∧
    (∀ q a b, PairCost (tensor (feasible y)) q a b ↔ PairCost (Source.allSlices x) q a b) := by
  have ri : Function.LeftInverse (Sum.map (id : Bool → Bool) (cut x y))
      (Sum.map (id : Bool → Bool) (includeWord h.1)) := by
    rintro (i|i)
    · rfl
    · exact congrArg Sum.inr ((retract h).1 i)
  exact reindex_exact ri (funext (retract h).2)

theorem every_instance {φ : CNF} (legal : φ.Is3CNF) :
    ∃ y : Word, y.length = 15*φ.encode.length+14 ∧ matchesTable φ.encode y ∧
      (∀ r, Width (tensor (feasible y)) r ↔ Width (Source.allSlices φ.encode) r) ∧
      ∀ q a b, PairCost (tensor (feasible y)) q a b ↔
        PairCost (Source.allSlices φ.encode) q a b := by
  obtain ⟨y,len,h⟩ := pointwise legal
  exact ⟨y,len,h,all_costs h⟩

/-- A single FP routine writes all the tautologies once the hint is
available. This part requires no SAT decision. -/
theorem prefix_fp : prefixCode ∈ FP := by
  let emit := fun b : Bool => (Public.tag b).encode ++ [true,false]
  let E := fun z => if Assignment.get (pairFst z) (pairSnd z).length
    then emit true else emit false
  have fe : E ∈ FP := (FPPred.getBit pairFst_mem_FP UnaryFn.index).ite_mem_FP
    (constFn_mem_FP _) (constFn_mem_FP _)
  have all (s : Word) : prefixCode s = s.flatMap emit := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      rw [List.flatMap_cons,← ih]
      rfl
  refine mem_FP_of_eq (flatMap_range_mem_FP fe id_mem_FP) fun s => ?_
  have recode : (List.range s.length).map (Assignment.get s) = s := by
    apply List.ext_getElem (by simp)
    intro i _ h
    simp [Assignment.get,h]
  rw [all]
  conv_rhs => rw [← recode,List.flatMap_map]
  apply congrArg (fun g : ℕ → Word => (List.range s.length).flatMap g)
  funext i
  simp only [E,pairFst_pair,pairSnd_pair,List.length_replicate,Function.comp_apply]
  cases Assignment.get s i <;> rfl

def wrapWith (f : Word → Word) (x : Word) := prefixCode (padded x (f x)) ++ x

theorem wrap_fp {f : Word → Word} (fp : f ∈ FP) : wrapWith f ∈ FP := by
  have len := (UnaryFn.length id_mem_FP).add (UnaryFn.const 1)
  have bits := take_mem_FP (Cobham.appendFn_mem_FP fp (len.replicate_mem_FP false)) len
  exact Cobham.appendFn_mem_FP (mem_FP_comp bits prefix_fp) id_mem_FP

def UniformCopy :=
  ∃ g ∈ FP, ∀ φ : CNF, φ.Is3CNF →
    (g φ.encode).length = 15*φ.encode.length+14 ∧ matchesTable φ.encode (g φ.encode)

/-- The reverse compiler rechecks the returned word on the original
input. Malformed encodings cannot create a false positive. -/
theorem uniform_iff : UniformCopy ↔ P = NP := by
  constructor
  · rintro ⟨g,fg,ok⟩
    let f := fun x : Word => (guess (g x)).take (x.length+1)
    have ff : f ∈ FP := take_mem_FP (mem_FP_comp fg guess_fp)
      ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1))
    refine (Source.selector (q:=15) le_rfl).mp ⟨f,ff,(Source.preserves_iff _ le_rfl).mpr ?_⟩
    intro x sat
    obtain ⟨φ,rfl,legal,truth⟩ := (show x ∈ ThreeSAT.language from sat)
    have h := (ok φ legal).2
    have valid : ThreeSAT.Witness (g φ.encode) (guess (g φ.encode)) := (answers h).mp sat
    exact (h.2 _ (ThreeSAT.witness_length_le _ _ valid)).mp ⟨valid,valid⟩
  · intro eq
    obtain ⟨f,fp,keep⟩ := (Source.selector (q:=15) le_rfl).mpr eq
    have win := (Source.preserves_iff _ le_rfl).mp keep
    refine ⟨wrapWith f,wrap_fp fp,fun φ legal => ?_⟩
    rw [wrapWith,← joined]
    exact ⟨wrap φ _,hint_copies legal _ (win _)⟩

theorem target_iff :
    PNP.ArithmeticTransfer.SourceTransfer ↔ ¬ UniformCopy := by
  rw [uniform_iff]
  exact BarrierRoundTrip.Positive.Lap.r1_strength

theorem threshold_map (hq : 15 ≤ q) :
    (Source.expensive q ≤ₚ atTop q) ↔ P = NP := by
  rw [Source.threshold hq,(solved hq).1]
  constructor
  · rintro ⟨g,fp,red⟩
    have h : ThreeSAT.language = g ⁻¹' easy := Set.ext red
    exact ThreeSAT.NPHard_language.P_eq_NP_of_mem_P (h.symm ▸ mem_P_preimage fp easy_P)
  · intro eq
    obtain ⟨f,fp,keep⟩ := (Source.selector (q:=15) le_rfl).mpr eq
    have win := (Source.preserves_iff _ le_rfl).mp keep
    have good : ∃ y, y ∈ easy := by
      let s : DefectTensor.Axis 0 := fun i => Fin.elim0 i
      exact ⟨_,(trial_yes s (0:Sparse.Controls 0)).mpr rfl⟩
    obtain ⟨y,yes⟩ := good
    let noWord := ThreeSAT.fallbackEncoding
    have no : noWord ∉ easy := fun h => ThreeSAT.fallbackEncoding_not_mem_language (sound h)
    have hw : FPPred (fun z => z ∈ pairLang ThreeSAT.Witness) :=
      exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
    have test : FPPred (fun x => ThreeSAT.Witness x (f x)) :=
      (hw.comp (mem_FP_pair id_mem_FP fp)).of_iff fun x => mem_pairLang_pair _ _ _
    refine ⟨_,test.ite_mem_FP (constFn_mem_FP y) (constFn_mem_FP noWord),fun x => ?_⟩
    by_cases h : x ∈ ThreeSAT.language
    · simp [h,win _ h,yes]
    · have bad : ¬ThreeSAT.Witness x (f x) := fun v =>
        h ((ThreeSAT.mem_language_iff_witness x).mpr ⟨_,v⟩)
      simp [h,bad,no]

end
end VerifierLift.Control
