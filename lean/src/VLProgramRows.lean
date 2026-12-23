import VLRewire

/-! An arbitrary polynomial-time program can return any word at all.
Its entire error matrix is made of differences of two genuine rows.
Invalid answers become the empty closed row, exactly as Prow prescribes.
There is no hypothesis of bijectivity, correctness, or bounded errors. -/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip PNP
open VerifierLift.Orbit
open Source (Word)
open Shores (span)
variable {x a w : Word}

def errors (f : Word → Word) (x : Word) :=
  square x (fun a => Prow x (f (pair x a))) - square x (H x)

theorem charged_entries (f : Word → Word) (ha : a.length=span x) (hw : w.length=span x) :
    errors f x (name x a) (name x w) =
      indicator (Prow x (f (pair x a)) w) - indicator (H x a w) := by
  rw [errors,Matrix.sub_apply,on_pair _ ha hw,on_pair _ ha hw]

theorem local_bits {f : Word → Word} (hf : f ∈ FP)
    {u v t : Word → Word} (hu : u ∈ FP) (hv : v ∈ FP) (ht : t ∈ FP) :
    FPPred (fun z => Prow (u z) (f (pair (u z) (v z))) (t z)) ∧
    FPPred (fun z => H (u z) (v z) (t z)) :=
  ⟨(hp_fp hu (mem_FP_comp (mem_FP_pair hu hv) hf) ht).2,(hp_fp hu hv ht).1⟩

theorem thin_errors (f : Word → Word) (x : Word) (i j : SlotX x) : Thin (errors f x i j) := by
  rw [errors,Matrix.sub_apply,square,square,Matrix.of_apply,Matrix.of_apply]
  unfold indicator
  split_ifs <;> norm_num [Thin]

def endAt (x v : Word) := if live x v then name x v else name x (root x)

theorem endPin (x v : Word) : (profile x).pin (endAt x v) = name x (root x) := by
  change (if endAt x v ∈ active x then name x (root x) else endAt x v) = _
  by_cases h : live x v
  · rw [endAt,ite_eq_left h,ite_eq_left ((active_iff h.1.1).mpr h)]
  · simp [endAt,h]

theorem endValue (x v : Word) (hw : w.length=span x) :
    X x (endAt x v) (name x w) = indicator (Prow x v w) := by
  by_cases h : live x v
  · rw [X,endAt,ite_eq_left h,on_pair _ h.1.1 hw]
  · have bad : ¬Prow x v w := fun g => h ((public_answer x v).mp ⟨w,g⟩)
    rw [X,endAt,ite_eq_right h,on_pair _ (base x).1 hw]
    simp [indicator,bad,P_base]

theorem diffJ (x u v : Word) (j : SlotX x) :
    (profile x).J (endAt x u) j - (profile x).J (endAt x v) j =
    X x (endAt x u) j - X x (endAt x v) j := by
  simp only [Orbit.Prefix.J,Matrix.add_apply,Matrix.transpose_apply,Orbit.Prefix.Q,
    Matrix.of_apply,endPin,add_sub_add_right_eq_sub]
  rfl

private theorem vec_diff {I : Type} [Fintype I] (A J : Sq I) (i u v : I)
    (e : ∀ j, A i j=J u j-J v j) (z : I → ℝ) :
    A.mulVec z i=J.mulVec z u - (some v).elim 0 (J.mulVec z) := by
  change (∑ j, A i j*z j) = (∑ j, J u j*z j)-(∑ j, J v j*z j)
  simp only [e,sub_mul,Finset.sum_sub_distrib]

theorem as_edges (f : Word → Word) (x : Word) : (profile x).Edges (errors f x) := by
  intro i
  have to_edge (u v : SlotX x) (e : ∀ j, errors f x i j=(profile x).J u j-(profile x).J v j) :
      ∀ z, (errors f x).mulVec z i = (profile x).J.mulVec z u -
        (some v).elim 0 ((profile x).J.mulVec z) :=
    vec_diff _ _ _ _ _ e
  by_cases hi : inside x i
  · obtain ⟨a,ha,rfl⟩ := hi
    let u := f (pair x a)
    let v := perm x a
    refine ⟨endAt x u,some (endAt x v),to_edge _ _ (fun j => ?_)⟩
    rw [diffJ]
    by_cases hj : inside x j
    · obtain ⟨w,hw,rfl⟩ := hj
      rw [charged_entries _ ha hw,endValue _ _ hw,endValue _ _ hw,row]
    · have zero (y : Word) : X x (endAt x y) j=0 := by simp [X,square,hj]
      rw [zero,zero]
      simp [errors,square,hj]
  · refine ⟨i,some i,to_edge _ _ (fun j => ?_)⟩
    simp [errors,square,hi]

theorem program_dual (f : Word → Word) (x : Word) : Slender (errors f x) :=
  (profile x).slender (as_edges f x)

def debt (f : Word → Word) (x : Word) := (errors f x).rank

theorem zero_debt (f : Word → Word) (x : Word) :
    debt f x=0 ↔ ∀ a : Word, a.length=span x → ∀ w, H x a w ↔ Prow x (f (pair x a)) w := by
  rw [debt,DefectBill.zero_rank]
  constructor
  · intro eq a ha w
    by_cases hw : w.length=span x
    · have z := charged_entries f ha hw
      rw [eq,Matrix.zero_apply] at z
      by_cases h : H x a w <;> by_cases k : Prow x (f (pair x a)) w <;>
        simp [indicator,h,k] at z ⊢
    · have no : ¬live x w := fun h => hw h.1.1
      simp [H,Prow,no]
  · intro good
    rw [errors,sub_eq_zero]
    ext i j
    by_cases e : inside x i ∧ inside x j
    · obtain ⟨⟨a,ha,rfl⟩,⟨w,hw,rfl⟩⟩ := e
      rw [on_pair _ ha hw,on_pair _ ha hw,propext (good a ha w)]
    · simp [square,e]

theorem viable : (∃ f ∈ FP, ∀ x, debt f x=0) ↔ P=NP := by
  constructor
  · rintro ⟨f,hf,ok⟩
    exact root_lower ⟨_,mem_FP_comp (mem_FP_pair id_mem_FP (Shores.repeated_fp false)) hf,
      fun x => (zero_debt f x).mp (ok x) (root x) (base x).1⟩
  · intro eq
    obtain ⟨f,hf,ok⟩ := bridge.2.1.mpr eq
    exact ⟨f,hf,fun x => (zero_debt f x).mpr (fun a _ => ok x a)⟩

theorem copy_debt (x : Word) : debt pairSnd x=count x := by
  have eq : (fun a => Prow x (pairSnd (pair x a))) = Prow x := by
    funext a;rw [pairSnd_pair]
  rw [debt,errors,eq,raw_sub,(accounting x).1]

theorem via_permutation {f : Word → Word} {p : Equiv.Perm (SlotX x)}
    (h : supported x p) (ok : square x (fun a => Prow x (f (pair x a))) = permM p*X x) :
    debt f x = mismatch x p := by
  rw [debt,errors,ok,← moved_X]
  exact (profile x).frame.difference ((profile x).allow h) (profile x).intended

end
end VerifierLift.Loop
