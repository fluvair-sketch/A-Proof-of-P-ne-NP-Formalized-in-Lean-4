import CubeSecondClass

/-! On every sufficiently large canonical page of any active machine,
an entire family with one fixed, uniformly computable failure still
contains an NP-complete semantic question. No long padded input is
produced as an intermediate string. -/
namespace KnotRoundTrip.Next.Saturation.Mask.Puncture
open Complexity Complexity.TM Complexity.SAT Complexity.CircuitCode
open CoastlineQ.Own Feedback.Native FinalWeave.Cube Drop
open scoped Classical
noncomputable section
variable {j : ℕ} {M : TM j} {q : Polynomial ℕ} {H pad : ℕ} {φ : CNF}
def lowerBound (M : TM j) (H : ℕ) := (H+(Cylinder.desc M).length).size+131072
def page (M : TM j) (H n : ℕ) :=
  Cylinder.code M (List.replicate (lowerBound M H+n) false)
def candidate (M : TM j) (H : ℕ) (x : W) :=
  omitted (machine M) (2*(page M H x.length).length+3) x
def input (M : TM j) (H : ℕ) (x : W) := pair (page M H x.length) (candidate M H x).encode
def reduce (M : TM j) (H : ℕ) := input M H ∘ ThreeSAT.reduction

theorem placed (M : TM j) (H n : ℕ) :
    (page M H n).length=Cylinder.overhead M+lowerBound M H+n ∧
    131072≤(page M H n).length ∧ n≤(page M H n).length ∧
      ∃ pad≥H, Shore.page M pad=page M H n := by
  have len : (page M H n).length=Cylinder.overhead M+lowerBound M H+n := by
    rw [page,Cylinder.size,List.length_replicate,Nat.add_assoc]
  have s : 131072≤lowerBound M H := Nat.le_add_left ..
  refine ⟨len,by omega,by omega,?_⟩
  exact Cylinder.page M H _ (by rw [List.length_replicate];unfold lowerBound;omega)

theorem printed (M : TM j) (H : ℕ) : input M H∈FP := by
  have f := ((UnaryFn.const (lowerBound M H)).add (UnaryFn.length id_mem_FP)).replicate_mem_FP false
  have p : (fun x : W => page M H x.length)∈FP :=
    mem_FP_pair (constFn_mem_FP (Cylinder.desc M)) (Cobham.appendFn_mem_FP f (constFn_mem_FP [true]))
  have w := ((UnaryFn.const 2).mul (UnaryFn.length p)).add (UnaryFn.const 3)
  exact mem_FP_pair p (minus_print (machine M) w)
theorem uniform (M : TM j) (H : ℕ) : reduce M H∈FP :=
  mem_FP_comp ThreeSAT.reduction_mem_FP (printed M H)

def common (p c : W) (q : Polynomial ℕ) :=
  p∈Shore.dom ∧ c.length≤p.length^3 ∧ (Head.automatic p).length=Shore.width p ∧
    ¬demand p c (Head.automatic p) ∧
    (∀ r, ¬demand p c r → Aliases.init p r) ∧
    folded q p c=normal true ∧ Drop.output (folded q p c)=0xd93 ∧
    ∀ T, Core p T → Drop.output (restrictTo p c T)=0xd93

theorem real (h : Contract q) (alive : M.qstart≠M.qhalt)
    (size : φ.encode.length≤(Shore.page M pad).length)
    (big : 131072≤(Shore.page M pad).length) (ok : φ.Is3CNF) :
    let p := Shore.page M pad
    let C := focused M pad φ.encode
    Bare.original M pad C ∧ common p C.encode q ∧ (split p C.encode ↔ φ.Satisfiable) := by
  let p := Shore.page M pad
  let C := focused M pad φ.encode
  have time : φ.encode.length<Shore.span M pad := by rw [Shore.time_level];omega
  have fee : Bare.original M pad C :=
    minus_bill (Shore.time_level M pad) (by omega) size (Select.codec M pad).fit
  have tag := Head.actual M pad
  have fail : ¬demand p C.encode (Head.automatic p) := head_always alive time tag
  have no : ¬Crossing.Full p C.encode := fun f => fail (f.2 _ (Head.size tag))
  have miss : folded q p C.encode=normal true := by rw [cellwise h,decide_eq_true no]
  have valid : p∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  refine ⟨fee,⟨valid,fee.2,Head.size tag,fail,?_,miss,(congrArg Drop.output miss).trans words.2,
    fun T g => (congrArg Drop.output (whole g fee.2)).trans words.2⟩, Mask.split_iff alive ok size big⟩
  intro r bad
  obtain ⟨a,dec,_⟩ := (literal_failure alive time r).mp bad
  rw [Aliases.init,Aliases.clock_width valid,←Shore.time_level]
  exact Aliases.encoded (machine M) dec

theorem material (h : Contract q) (alive : M.qstart≠M.qhalt) (H : ℕ) (x : W) :
    let a := reduce M H x
    let p := pairFst a
    let c := pairSnd a
    (∃ pad≥H, Shore.page M pad=p ∧ ∃ C, Bare.original M pad C ∧ C.encode=c) ∧
      common p c q ∧ (x∈SAT.language ↔ a∈splitLanguage) := by
  obtain ⟨φ,eq,k⟩ := BarrierRoundTrip.Lift.canonical x
  have truth : x∈SAT.language ↔ φ.Satisfiable := by
    rw [ThreeSAT.mem_language_iff_reduction_mem,eq,ThreeSAT.encode_mem_language_iff,and_iff_right k]
  obtain ⟨_,big,sz,pad,high,id⟩ := placed M H φ.encode.length
  rw [←id] at big sz
  obtain ⟨fee,ok,sat⟩ := real h alive sz big k
  have same : candidate M H φ.encode = focused M pad φ.encode := by
    rw [candidate,←id,←Shore.time_level];rfl
  simp only [reduce,Function.comp_apply,eq,input,pairFst_pair,pairSnd_pair,same,←id,
    splitLanguage,Set.mem_ofPred_eq]
  exact ⟨⟨pad,high,rfl,_,fee,rfl⟩,ok,truth.trans sat.symm⟩

theorem complete : NPComplete splitLanguage := by
  obtain ⟨q,h⟩ := Shore.contract
  exact NPComplete.of_mem_of_reduction SAT.NPHard_language poly
    ⟨_,uniform Bare.loop 0,fun x => (material h Bare.active 0 x).2.2⟩

end
end KnotRoundTrip.Next.Saturation.Mask.Puncture

