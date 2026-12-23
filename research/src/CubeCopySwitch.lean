import CubeCopyView

/-! A single globally correct answerer. It is fixed before the machine,
page, formula, and two equal-length encodings are chosen. It is not
required to give the same answer on different input words. -/
namespace KnotRoundTrip.Next.Saturation.Copy
open Complexity Complexity.TM Complexity.CircuitCode Complexity.SAT CoastlineQ.Own
open Feedback.Native FinalWeave.Cube Drop
open scoped Classical
noncomputable section
variable {p u v : W} {q : Polynomial ℕ} {A B : W → W}

def selectByGate (A B : W → W) (x : W) :=
  if read (pairFst x) (pairSnd x)=true then B x else A x

theorem switcher (a : Crossing.contest A) (b : Crossing.contest B) :
    Crossing.contest (selectByGate A B) := by
  intro p valid c
  rw [selectByGate]
  split
  · exact b p valid c
  exact a p valid c

theorem same_program (e : Complexity.P=Complexity.NP) (q : Polynomial ℕ) (price : Contract q) :
    ∃ R∈FP, Crossing.contest R ∧
    ∀ p u v, Display p u v q →
      let y := defend R p u
      let z := defend R p v
      y=Head.automatic p ∧ (y=z ↔ ¬Mask.split p v) ∧
        (Semantic.same p y z ↔ ¬Mask.split p v) ∧
        physical p u y=physical p v z ∧ physical p v z=normal true := by
  obtain ⟨A,B,fa,fb,a,b,k⟩ := Mask.Puncture.policies e
  have fp : selectByGate A B∈FP := read_fp.ite_mem_FP fb fa
  refine ⟨_,fp,switcher a b,fun p u v g => ?_⟩
  have hit : ¬demand p v (Head.automatic p) := mt (g.same _).mpr g.blanks
  obtain ⟨i,_,_,i'⟩ := k p u g.blanks
  obtain ⟨j,d,s,j'⟩ := k p v hit
  have literal : pair p v∈Mask.splitLanguage ↔ Mask.split p v := by
    simp only [Mask.splitLanguage,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  have l : defend (selectByGate A B) p u=A (pair p u) := by
    simp [defend,selectByGate,g.zero]
  have r : defend (selectByGate A B) p v=B (pair p v) := by
    simp [defend,selectByGate,g.one]
  have left := (i' _ price).1.trans g.outside.1
  have right := (j' _ price).2.trans g.outside.2
  rw [l,r]
  exact ⟨i,by rw [i,←j,d,literal],by rw [i,←j,s,literal],left.trans right.symm,right⟩

variable {j H : ℕ} {M : TM j}
theorem show_pair (h : Contract q) (go : M.qstart≠M.qhalt) (H : ℕ) (x : W) :
    let y := Mask.Puncture.reduce M H x
    let p := pairFst y
    let u := produce false y
    let v := produce true y
    Display p u v q ∧ (Mask.split p v ↔ x∈SAT.language) ∧
      ∃ pad≥H, Shore.page M pad=p ∧
        ∀ b, ∃ C, Bare.original M pad C ∧ C.encode=produce b y := by
  obtain ⟨φ,eq,ok⟩ := BarrierRoundTrip.Lift.canonical x
  have truth : x∈SAT.language ↔ φ.Satisfiable := by
    rw [ThreeSAT.mem_language_iff_reduction_mem,eq,ThreeSAT.encode_mem_language_iff,and_iff_right ok]
  obtain ⟨_,big,sz,pad,high,id⟩ := Mask.Puncture.placed M H φ.encode.length
  rw [←id] at big sz
  have same : Mask.Puncture.candidate M H φ.encode =
      Mask.focused M pad φ.encode := by
    rw [Mask.Puncture.candidate,←id,←Shore.time_level];rfl
  simp only [Mask.Puncture.reduce,Function.comp_apply,eq,Mask.Puncture.input,
    pairFst_pair,pairSnd_pair,same,←id]
  obtain ⟨d,_,cost,k⟩ := page h go big sz
  exact ⟨d,k.trans ((Mask.split_iff go ok sz big).trans truth.symm),pad,high,rfl,cost⟩

end
end KnotRoundTrip.Next.Saturation.Copy
