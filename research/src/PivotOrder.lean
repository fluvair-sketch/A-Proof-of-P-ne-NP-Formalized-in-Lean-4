import PivotShape
import PivotResult

/-! The actual priority ordering is computable in ordinary P for
a fixed program. No evaluation of the exponential clock table. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {x y z p r c : Bits} {d j k t w u b : ℕ} {D : TMDesc}

open PNPBlueprint.FixedAlternation
variable {A : TM k} {pad : ℕ}

def fields (p : Bits) := 2*p.length+3
def priority (u b : ℕ) (p r s : Bits) :=
  let w := fields p
  let ar := tag u b w r
  let bs := tag u b w s
  (¬ar ∧ bs) ∨ (ar ∧ bs ∧ nativeBinaryLess (stamp w r) (stamp w s))
def preceding (u b : ℕ) (p r s : Bits) :=
  priority u b p r s ∨ (¬priority u b p s r ∧ nativeBinaryLess r s)
def widthOf (A : TM k) := (fixedNativeDesc A).w
def stateOf (A : TM k) := (Verdict.rule A).hot.val

variable {P R S : Bits → Bits}
theorem field_fp (f : P∈FP) : UnaryFn (fun z => fields (P z)) :=
  ((UnaryFn.const 2).mul (UnaryFn.length f)).add (UnaryFn.const 3)
theorem priority_fp (u b : ℕ) (f : P∈FP) (g : R∈FP) (a : S∈FP) :
    FPPred (fun z => priority u b (P z) (R z) (S z)) := by
  have h := field_fp f
  have i := tag_fp u b h g
  have j := tag_fp u b h a
  exact (i.not.and j).or
    (i.and (j.and (nativeBinaryLess_FP (stamp_fp h g) (stamp_fp h a))))
theorem preceding_fp (u b : ℕ) (f : P∈FP) (g : R∈FP) (a : S∈FP) :
    FPPred (fun z => preceding u b (P z) (R z) (S z)) :=
  (priority_fp u b f g a).or ((priority_fp u b f a g).not.and (nativeBinaryLess_FP g a))

theorem flagLaw (h : real A pad) (r : Bits) :
    tag (widthOf A) (stateOf A) (fields (page A pad)) r ↔
      Cut.ghost (Verdict.pack A pad) (Verdict.rule A) 0 r := by
  let X := Verdict.pack A pad
  have clk : X.w=fields (page A pad) := time_level A pad
  have limit : X.d=2^(X.w-1) := by
    rw [Stretch.span_exact,clk,fields]
    rfl
  rw [←clk]
  exact marks (P:=X) (negative h) rfl limit (Cut.author A) r

theorem shape_time {x : Bits} (h : x.length=Shore.width (page A pad)) :
    (stamp (fields (page A pad)) x).length=fields (page A pad) := by
  have t := h.trans (packet_length A pad)
  rw [show span A pad=fields (page A pad) from time_level A pad,Coast.Native.trialBitLength] at t
  rw [stamp,slotSlice,List.length_take,List.length_drop];omega

theorem physical_time (h : real A pad) (l : x.length=Shore.width (page A pad))
    (k : y.length=Shore.width (page A pad)) :
    priority (widthOf A) (stateOf A) (page A pad) x y ↔
    weight (Verdict.pack A pad) (Verdict.rule A) x < weight (Verdict.pack A pad) (Verdict.rule A) y := by
  let B := Verdict.pack A pad
  let F := Verdict.rule A
  have eq (r) : Coast.Native.readNatField r 2 B.w=Nat.fromBits (stamp (fields (page A pad)) r) := by
    rw [show B.w=fields (page A pad) from time_level _ _];rfl
  have t := (shape_time l).trans (shape_time k).symm
  change _ ↔ weight B F x<weight B F y
  simp only [priority,flagLaw h,nativeBinaryLess_exact,t,and_true,true_and,weight,eq,B,F]
  split_ifs <;> simp_all only [not_true_eq_false,not_false_eq_true,iff_self,true_and,and_true,
    false_and,and_false,or_false,false_or,true_or,Nat.succ_pos,Nat.not_lt_zero,Nat.succ_lt_succ_iff]

end
end KnotRoundTrip.Next.Shore.Pivot
