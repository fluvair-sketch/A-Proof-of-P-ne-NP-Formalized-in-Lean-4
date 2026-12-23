import XCarrier

/-! Top of the carrier family. Its single exact public rule is sound on
all inputs and achieves the original price one, uniformly on all carriers. -/
namespace KnotRoundTrip.Next.Carrier
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best Public Built allowed marks)
open Register (Gate origin)
open Shores (span payload)
open Plain (price sound)
open scoped Classical
noncomputable section

def full (x : W) := List.replicate (x.length+1) true
def crown (x : W) := Shape.encode (span x) (full x)
def base : Gate := fun x a => decide (candidate x a ∧
    ¬(candidate x (crown x) ∧ Thread.leading a (crown x)))

theorem address_fp {x w : W → W} (f : x∈FP) (h : w∈FP) :
    (fun z => Shape.encode (span (x z)) (w z)) ∈ FP := by
  have n := (Shores.span_fp.comp f).sub
    (((UnaryFn.const 2).mul (UnaryFn.length h)).add (UnaryFn.const 3))
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [true])
    (Cobham.appendFn_mem_FP (mem_FP_comp h Shape.double_fp)
      (Cobham.appendFn_mem_FP (constFn_mem_FP [true,false]) (n.replicate_mem_FP true)))

theorem crown_fp : crown∈FP :=
  address_fp id_mem_FP (((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)).replicate_mem_FP true)

theorem public_base : Public base := by
  have c := mem_FP_comp pairFst_mem_FP crown_fp
  exact ((Thread.candidate_fp pairFst_mem_FP pairSnd_mem_FP).and
    ((Thread.candidate_fp pairFst_mem_FP c).and
    (Thread.leading_fp pairSnd_mem_FP c)).not).of_iff fun _ => decide_eq_true_iff.symm

theorem safe_base {x y : W} (b : Built x y) : sound x y (base x) := by
  intro a p n
  have u := (b.2.1 _).mpr (allowed.mp p)
  apply (b.2.2 _ u).mpr
  intro j
  exact of_decide_eq_false n ⟨j.1,fun t => not_lt_of_ge (j.2 _ t.1)
    ((Thread.leading_iff _ _ t.2.1).mp t.2)⟩

theorem full_valid (t : W) : ThreeSAT.Witness (board t) (full (board t)) := by
  have l := enough t
  obtain ⟨k,e⟩ : ∃ k, (board t).length+1=k+2 := ⟨(board t).length-1,by omega⟩
  rw [full,e,List.replicate_succ,List.replicate_succ]
  apply witness
  rw [List.length_replicate,e]

theorem form (x : W) : crown x=true::Peak.endPart (x.length+1) 1 := by
  simp only [crown,Shape.encode,full,SAT.doubleBits_replicate_true,List.length_replicate,Peak.endPart]
  rw [show span x-(2*(x.length+1)+3)=1 by unfold span;omega]

theorem highest (t : W) : best (board t) (crown (board t)) := by
  let x := board t
  refine ⟨Shape.accepted (full_valid t),?_⟩
  rintro a ⟨l,e|⟨h,q⟩⟩
  · rw [e]
    exact (Thread.preferred (Shores.repeated_side _ _) (show Shores.side (crown x)=true from rfl)
      (by rw [Shores.repeated,List.length_replicate,span];omega)).le
  have len := ThreeSAT.witness_length_le _ _ q
  cases a with
  | nil => simp [span] at l
  | cons c u =>
    change c=true at h;subst c
    rw [form]
    apply Shape.prepend_le
    apply Peak.upper
    · rw [List.length_cons,span] at l;omega
    change (pairFst u).length≤(board t).length+1 at len
    rw [Assignment.get,List.getElem?_eq_none len];rfl

theorem actual (t a : W) : base (board t) a=true ↔ a=crown (board t) := by
  have m := highest t
  rw [base,decide_eq_true_iff]
  constructor
  · rintro ⟨h,n⟩
    exact le_antisymm (m.2 _ h) (le_of_not_gt fun l => n
      ⟨m.1,(Thread.leading_iff _ _ (h.1.trans m.1.1.symm)).mpr l⟩)
  rintro rfl
  exact ⟨m.1,fun t => lt_irrefl _ ((Thread.leading_iff _ _ rfl).mp t.2)⟩

theorem optimum {t y : W} (b : Built (board t) y) :
    price (board t) y (base (board t))=1 := by
  apply ((Plain.tight b _).mpr _).2
  intro a _
  exact Bool.eq_iff_iff.mpr ((actual t a).trans (by
    rw [Thread.marked,decide_eq_true_iff,Thread.singleton b
      ((Thread.missing b _).mpr (highest t))]))

theorem exact_cut (t : W) :
    base (board t) (Guard.start (board t))=false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne,actual]
  intro e
  have v := congrArg payload e
  rw [Guard.start,crown,Shape.decoded,Shape.decoded] at v
  simp [full,List.replicate_succ] at v

end
end KnotRoundTrip.Next.Carrier
