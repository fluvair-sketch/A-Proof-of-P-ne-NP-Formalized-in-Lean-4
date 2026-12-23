import VLBatchExact

/-!
Use one verifier call as the entire source-dependent factor. The
synthesis factor depends only on L, the subset index, and the candidate.
It is the same for 3SAT and the FP-selectable control. -/
namespace VerifierLift.Zeta
noncomputable section
open scoped Classical
open Complexity Complexity.SAT Finset
open Tables (Index)
open DefectTensor (Axis)
variable {L : ℕ}

theorem down {s t : SetN} (h : s ⊆ t) (ok : t ∈ faces L) : s ∈ faces L := by
  obtain ⟨φ,leg,e,sub⟩ := (mem_faces t).mp ok
  exact (mem_faces s).mpr ⟨φ,leg,e,h.trans sub⟩

def kernel (a b : Key L) : ℝ :=
  if a.val ⊆ b.val then (-1:ℝ)^(b.val.card-a.val.card) else 0

def synth (a : Key L) (w : Index L) := ∑ b : Key L, kernel a b * mon b.val w

theorem row_sum (s : Key L) (f : SetN → ℝ) :
    diff s.val f = ∑ t : Key L, f t.val * kernel t s := by
  have covers : s.val.powerset ⊆ faces L :=
    fun u hu => down (mem_powerset.mp hu) s.property
  let h := fun u : SetN => f u * (if u ⊆ s.val then (-1:ℝ)^(s.val.card-u.card) else 0)
  have e : diff s.val f = ∑ u ∈ s.val.powerset, h u := by
    refine sum_congr rfl fun u hu => ?_
    unfold h
    rw [ite_eq_left (mem_powerset.mp hu),mul_comm]
  refine e.trans ((sum_subset covers ?_).trans (Finset.sum_attach (faces L) h).symm)
  intro u _ no
  have ne : ¬u ⊆ s.val := fun p => no (mem_powerset.mpr p)
  simp [h,ne]

theorem samples (z : Axis L) (w : Index L) :
    eval z w = ∑ a : Key L, eval z (sample L a.val) * synth a w := by
  rw [expansion z w]
  simp only [coef,row_sum,synth,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem basis (a b : Key L) : synth a (sample L b.val) = if b=a then 1 else 0 := by
  have ok := mem_powerset.mp (mem_filter.mp b.property).1
  let f := fun s : SetN => if s = a.val then (1:ℝ) else 0
  have point (t : Key L) : diff t.val f = kernel a t := by
    rw [row_sum,Finset.sum_eq_single_of_mem a (mem_univ _)]
    · simp [f]
    · intro u _ ne
      have no : u.val ≠ a.val := fun he => ne (Subtype.ext he)
      simp [f,no]
  have eq : ∑ t : Key L, kernel a t * mon t.val (sample L b.val) =
      ∑ s ∈ faces L, diff s f * (if s ⊆ b.val then 1 else 0) := by
    refine Eq.trans ?_ (sum_attach _ _)
    change (∑ t : Key L, _) = ∑ t : Key L, diff t.val f * _
    refine sum_congr rfl fun t _ => ?_
    rw [mon,restored ok,point]
  rw [synth,eq]
  simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  have support : (faces L).filter (fun s => s ⊆ b.val) = b.val.powerset := by
    ext u
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun p => ⟨down p b.property,p⟩⟩
  rw [support,inversion]
  simp [f]

def bitOf (V : Source.Word → Source.Word → Prop) (z : Axis L) (w : Index L) : ℝ :=
  if V (List.ofFn z) w.val then 1 else 0

theorem for_either {V : Source.Word → Source.Word → Prop} (which : V ∈ ({ThreeSAT.Witness,Range.R} :
    Set (Source.Word → Source.Word → Prop))) (z : Axis L) (w : Index L) :
    bitOf V z w = ∑ a : Key L, bitOf V z (sample L a.val) * synth a w := by
  rcases which with rfl|e
  · exact samples z w
  have eq : V = Range.R := e
  subst V
  have h := Range.back_copy (List.ofFn z)
  obtain ⟨u,hu⟩ := Area.recode _ (h.1.symm.trans List.length_ofFn)
  have same (v : Index L) : bitOf Range.R z v = eval u v := by
    unfold bitOf eval
    rw [hu]
    simp only [h.2]
  simp only [same]
  exact samples u w

theorem any_sample (z : Axis L) :
    List.ofFn z ∈ ThreeSAT.language ↔
    ∃ a : Key L, ThreeSAT.Witness (List.ofFn z) (sample L a.val).val := by
  constructor
  · intro yes
    obtain ⟨w,valid⟩ := (ThreeSAT.mem_language_iff_witness _).mp yes
    have len := ThreeSAT.witness_length_le _ _ valid
    rw [List.length_ofFn] at len
    let addr : Index L := ⟨w,mem_keySet.mpr ⟨len,trivial⟩⟩
    have hit : eval z addr = 1 := ite_eq_left valid
    by_contra! none
    rw [samples] at hit
    have no (a : Key L) : eval z (sample L a.val) = 0 := ite_eq_right (none a)
    simp only [no,zero_mul,sum_const_zero] at hit
    exact zero_ne_one hit
  · rintro ⟨a,h⟩
    exact (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,h⟩

end
end VerifierLift.Zeta
