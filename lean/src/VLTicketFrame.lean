import VLPrefixFrame
import VLLoopHistories

/-! Realization on the actual N=2^(3s) slots. Arbitrary permutations
away from the canonical tickets are not silently counted as rewiring
the source; every slot outside the candidates and root stays put. -/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open PNP Replay BarrierRoundTrip Orbit
open Source (Word)
open Shores (span)
variable {x a w : Word}

def rotate (x : Word) (i : SlotX x) :=
  if inside x i then name x (perm x (decode x i)) else i

theorem rotation (h : a.length=span x) :
    rotate x (name x a)=name x (perm x a) := by
  rw [rotate,ite_eq_left (recorded h),undo h]

theorem loc (h : a.length=span x) : (perm x a).length=span x :=
  (preserves (match_perm _ _)).trans h

theorem rot_in (i : SlotX x) : inside x (rotate x i) ↔ inside x i := by
  by_cases h : inside x i
  · obtain ⟨a,ha,rfl⟩ := h
    rw [rotation ha]
    exact iff_of_true (recorded (loc ha)) (recorded ha)
  · rw [rotate,ite_eq_right h]

theorem injection (x : Word) : Function.Injective (rotate x) := by
  intro i j eq
  have h : inside x i ↔ inside x j := by rw [← rot_in,eq,rot_in]
  by_cases a : inside x i
  · obtain ⟨b,hb,rfl⟩ := h.mp a
    obtain ⟨v,hv,rfl⟩ := a
    rw [rotation hv,rotation hb] at eq
    exact congrArg _ ((perm x).injective ((distinct (loc hv) (loc hb)).mp eq))
  · have b := mt h.mpr a
    rwa [rotate,rotate,ite_eq_right a,ite_eq_right b] at eq

def clock (x : Word) : Equiv.Perm (SlotX x) :=
  Equiv.ofBijective (rotate x) (injection x).bijective_of_finite

theorem clock_on (h : a.length=span x) :
    clock x (name x a) = name x (perm x a) := rotation h

theorem clock_off (i : SlotX x) (off : i ∉ active x) (ne : i≠name x (root x)) :
    clock x i=i := by
  by_cases h : inside x i
  · obtain ⟨a,ha,rfl⟩ := h
    have out : ¬Thread.candidate x a := fun c =>
      off ((active_iff ha).mpr ⟨c,fun e => ne (congrArg _ e)⟩)
    rw [clock_on ha,outside (match_perm x a) out]
  · change rotate x i = i
    rw [rotate,ite_eq_right h]

def X (x : Word) := square x (Prow x)

theorem supportX (i j : SlotX x) (nz : X x i j≠0) : i∈active x ∧ j∈active x := by
  by_cases h : inside x i ∧ inside x j
  · obtain ⟨⟨a,ha,rfl⟩,⟨w,hw,rfl⟩⟩ := h
    rw [X,on_pair _ ha hw] at nz
    have good : Prow x a w := Classical.byContradiction fun no =>
      nz (by simp [indicator,no])
    exact ⟨(active_iff ha).mpr ((public_answer x a).mp ⟨w,good⟩),
      (active_iff hw).mpr good.1⟩
  · exact (nz (by rw [X,square,Matrix.of_apply,ite_eq_right h])).elim

theorem moved_X (x : Word) : permM (clock x) * X x = square x (H x) := by
  ext i j
  rw [Orbit.left,X]
  have loc' : inside x (clock x i) ↔ inside x i := rot_in _
  by_cases e : inside x i ∧ inside x j
  · obtain ⟨⟨a,ha,rfl⟩,⟨w,hw,rfl⟩⟩ := e
    rw [clock_on ha,on_pair _ (loc ha) hw,on_pair _ ha hw,row]
  · simp only [square,Matrix.of_apply,loc',ite_eq_right e]

def profile (x : Word) : Orbit.Prefix (SlotX x) where
  live := active x
  root := name x (root x)
  off := root_off x
  c := clock x
  outside := clock_off
  X := X x
  row i no j := Classical.byContradiction fun ne => no (supportX i j ne).1
  col j no i := Classical.byContradiction fun ne => no (supportX i j ne).2
  gap i j := by
    have h : X x - permM (clock x)*X x=matrix x := by rw [moved_X,X,raw_sub]
    have z := congrArg (fun A : Square (3*span x) => A i j) h
    change (X x - permM (clock x)*X x) i j=matrix x i j at z
    rw [Matrix.sub_apply,Orbit.left] at z
    exact z

theorem profile_Q (x : Word) : (profile x).Q = 1-matrix x := by
  have h : X x-permM (clock x)*X x=1-(profile x).Q := (profile x).close
  rw [moved_X,X,raw_sub] at h
  rw [h,sub_sub_cancel]

theorem sizes (x : Word) : (profile x).Q.rank = 2^(3*span x)-count x ∧
    Orbit.length (clock x) = count x := by
  have e := (profile x).frame.second (profile x).intended
  change (X x - permM (clock x)*X x).rank = _ at e
  rw [moved_X,X,raw_sub] at e
  exact ⟨by rw [profile_Q,(accounting x).2],e.symm.trans (accounting x).1⟩

theorem length_of_clock (x : Word) :
    Fintype.card (Label (clock x)) + count x = 2^(3*span x) := by
  have h := Orbit.formula (clock x)
  rw [(sizes x).2,Fintype.card_fin,add_comm] at h
  exact h

theorem integralX (x : Word) : Determinant.Dyadic 0 (X x) := by
  intro i j
  unfold X square indicator
  rw [Matrix.of_apply,pow_zero,one_mul]
  split
  · split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  · exact ⟨0,by simp⟩

end
end VerifierLift.Loop
