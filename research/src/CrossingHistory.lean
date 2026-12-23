import CrossingHeader

/-! The exact shrinking horizontal net. At the first visit just after a retained prefix, the complete set of earlier read symbols selects precisely the block of suffix completions. This statement uses the actual path of the one input head. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits
open Coast.Native (words words_iff)
def history (M : TM j) (x : Bits) (t : ℕ) :=
  (Cylinder.block M x.length).filter (fun y => samePast M x y t)
def jointSet (M : TM j) (x : Bits) (t : ℕ) :=
  (Cylinder.block M x.length).filter (fun y => joint M x y t)
def completions (M : TM j) (p : Bits) (n : ℕ) :=
  (words n).image (fun y => Cylinder.code M (p++y))
theorem same_window (M : TM j) (x : Bits) (t : ℕ) :
    jointSet M x t=history M x (t+1) := by
  ext y
  simp only [jointSet,history,Finset.mem_filter,Elevator.Third.intersection]

theorem lower (r : header M <+: x) (h : M.DecidesInTime Shore.Q T)
    (stop : M.halted (run M x t)) :
    x.length+1<t := by
  obtain ⟨s,e,_⟩ := reaches h (Nat.succ_pos x.length) r le_rfl
  have v : s≤t := by
    by_contra! k
    have same : pos M x s=pos M x t := by rw [pos,after M x k.le stop];rfl
    exact (ne_of_lt (e.2 _ k)) (same.symm.trans e.1)
  have ex := extension h r t
  have no : s≠t := by
    rintro rfl
    obtain ⟨z,⟨u,w⟩,b⟩ := ex
    have a : agrees x z (x.length+1) := common (u:=[]) (List.append_nil _).symm w.symm rfl
    have d := shared a e.2
    have f : (run M x s).state=(run M z s).state := congrArg Prod.fst (local_eq M d)
    exact b (f.symm.trans stop)
  exact (e.1.symm.trans_le (speed M x s)).trans_lt (lt_of_le_of_ne v no)

theorem exactly_past (a : arrival M x (p.length+1) t) (r : p <+: x)
    (s : y.length=x.length) :
    samePast M x y t ↔ p <+: y := by
  obtain ⟨m,b⟩ := r
  rw [spatial,(old_cross M x a).1]
  exact ⟨Tail.prefix_word b.symm s,fun ⟨i,c⟩ => common b.symm c.symm rfl⟩

theorem inside (M : TM j) (p u : Bits) :
    header M++p <+: Cylinder.code M (p++u) :=
  ⟨u++[true],by rw [with_header]; simp [List.append_assoc]⟩

theorem open_iff (M : TM j) (p v : Bits) (h : p.length ≤ v.length) :
    header M++p <+: Cylinder.code M v ↔ p <+: v := by
  rw [with_header,List.prefix_append_right_inj]
  constructor
  · intro e
    have k := List.prefix_iff_eq_take.mp e
    rw [List.take_append_of_le_length h] at k
    exact List.prefix_iff_eq_take.mpr k
  intro e
  exact e.trans (List.prefix_append _ _)

set_option maxHeartbeats 720000 in
theorem census (u v : Bits)
    (a : arrival M (Cylinder.code M (u++v)) ((header M++u).length+1) t) :
    history M (Cylinder.code M (u++v)) t=completions M u v.length := by
  let x := Cylinder.code M (u++v)
  have len : x.length-Cylinder.overhead M=u.length+v.length := by
    simp [x,Cylinder.size]
  ext y
  rw [history,Finset.mem_filter,Cylinder.block,completions,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro ⟨⟨z,r,rfl⟩,k⟩
    have l : z.length=u.length+v.length := ((words_iff ..).mp r).trans len
    have b : (Cylinder.code M z).length=x.length := by
      simp only [x,Cylinder.size,List.length_append,l]
    have pre := (exactly_past a (inside M u v) b).mp k
    obtain ⟨s,f⟩ := (open_iff M u z (by omega)).mp pre
    have m : s.length=v.length := by
      have e := congrArg List.length f
      rw [List.length_append] at e
      omega
    exact ⟨s,(words_iff ..).mpr m,congrArg (Cylinder.code M) f⟩
  rintro ⟨s,h,rfl⟩
  have m := (words_iff ..).mp h
  have e : (Cylinder.code M (u++s)).length=x.length := by simp [x,Cylinder.size,m]
  exact ⟨⟨_,(words_iff ..).mpr (by rw [len,List.length_append,m]),rfl⟩,
    (exactly_past a (inside M u v) e).mpr (inside M u s)⟩

theorem many (M : TM j) (p : Bits) (n : ℕ) :
    (completions M p n).card=2^n := by
  have f : Function.Injective (fun v => Cylinder.code M (p++v)) :=
    fun _ _ e => List.append_cancel_left (Cylinder.injective M e)
  rw [completions,Finset.card_image_of_injective _ f,Cylinder.card]

end
end KnotRoundTrip.Next.Crossing
