import PaperTen

/-! Successive turns consume only the current public representative
and the new request. The update order can be reversed or batched.
Previously requested data never need to be supplied again. -/
namespace Elevator.Paper
open Complexity Middle
open scoped Classical
noncomputable section

def update (p : Frame) (xs : List Slot) : Frame :=
  (p.1,(decide (responds p false xs),decide (responds p true xs)),p.2.2)
def extend (w : W) (xs : List Slot) := print (update (summary w) xs)

theorem update_bit (p : Frame) (xs : List Slot) (b : Bool) :
    allow (update p xs).2.1 b=true ↔ responds p b xs := by
  cases b <;> simp [update,allow]

theorem update_ok {p : Frame} (h : Legal p) (xs : List Slot) : Legal (update p xs) := by
  refine ⟨fun b e => h.1 b (((update_bit _ _ _).mp e).1),fun e => ?_⟩
  have t : p.2.2=true := e
  have exactBit (b : Bool) : allow (update p xs).2.1 b=true :=
    (update_bit _ _ _).mpr ⟨by rw [h.2 t];cases b <;> rfl,fun _ _ => .inl t⟩
  exact Prod.ext (exactBit false) (exactBit true)

theorem add (p : Frame) (xs ys : List Slot) (b : Bool) :
    responds (update p xs) b ys ↔ responds p b (xs++ys) := by
  rw [responds,update_bit]
  change responds p b xs ∧ (∀ s∈ys, p.2.2=true ∨ s≠lost b) ↔ _
  simp only [responds,List.mem_append]
  constructor
  · rintro ⟨⟨a,l⟩,r⟩
    exact ⟨a,fun s m => m.elim (l s) (r s)⟩
  · rintro ⟨a,h⟩
    exact ⟨⟨a,fun s m => h s (.inl m)⟩,fun s m => h s (.inr m)⟩

theorem compose (p : Frame) (xs ys : List Slot) :
    update (update p xs) ys=update p (xs++ys) := by
  have h (b : Bool) : allow (update (update p xs) ys).2.1 b=allow (update p (xs++ys)).2.1 b :=
    Bool.eq_iff_iff.mpr ((update_bit _ _ _).trans ((add p xs ys b).trans (update_bit _ _ _).symm))
  exact Prod.ext rfl (Prod.ext (Prod.ext (h false) (h true)) rfl)

theorem symmetry (p : Frame) (xs ys : List Slot) :
    update (update p xs) ys=update (update p ys) xs := by
  rw [compose,compose]
  have h (b : Bool) : responds p b (xs++ys) ↔ responds p b (ys++xs) := by
    simp only [responds,List.mem_append,or_comm]
  exact Prod.ext rfl (Prod.ext (Prod.ext (decide_eq_decide.mpr (h false))
    (decide_eq_decide.mpr (h true))) rfl)

theorem batch (w : W) (xs ys : List Slot) :
    extend (extend w xs) ys=extend w (xs++ys) := by
  unfold extend
  have h : Legal (summary w) := legal _ _
  rw [restore (update_ok h xs),compose]

theorem late (z : W) (xs : List Slot) (b : Bool) :
    let w := extend (compressAll z) xs
    allow (summary w).2.1 b=true ↔ anchor z b xs := by
  dsimp only [extend]
  have h : Legal (whole z) := legal _ _
  rw [replay,restore (update_ok h xs),update_bit,all_contexts]

theorem redundant_mode (q : W) (mask : possibilities q ≠ both) (l r : W) :
    compressAll (pair q (jobs true l r)) = compressAll (pair q (jobs false l r)) := by
  apply (quotient _ _).mpr
  have eq (d b : Bool) (xs : List Slot) :
      anchor (pair q (jobs d l r)) b xs ↔
        allow (possibilities q) b=true ∧ (∀ i<l.length, Middle.request l r i≠lost b) ∧
        ∀ s∈xs, s≠lost b := by
    simp only [anchor,raw,←permission,initial,mode,size,col,taskAt,pairFst_pair,pairSnd_pair,
      jobs,Middle.request]
    apply and_congr_right
    intro ok
    simp [policy _ _ _ _ ok,flexible,mask]
  exact ⟨fun b => by simp only [Left,pairFst_pair], fun b xs => (eq _ b xs).trans (eq _ b xs).symm⟩

theorem mode_needed :
    let s := install both (jobs true [] [])
    let d := install both (jobs false [] [])
    (s∈Middle.original ∧ d∈Middle.original) ∧
    (whole s).1=(whole d).1 ∧ (whole s).2.1=(whole d).2.1 ∧
    (whole s).2.2=false ∧ (whole d).2.2=true ∧
    ¬anchor s false [(true,true)] ∧ anchor d false [(true,true)] := by
  let s := install both (jobs true [] [])
  let d := install both (jobs false [] [])
  have e (b : Bool) :
      whole (install both (jobs b [] []))=(both,both,!b) := by
    rw [←computed,transfer,summary,board_state]
    have m := parse both b [] []
    have a (t : Bool) : allow (profile both (board both (jobs b [] []))).2.1 t=true := by
      apply (bits _ _ _).mpr
      exact ⟨by cases t <;> rfl,by rw [m.2.2.1];simp⟩
    refine Prod.ext rfl (Prod.ext (Prod.ext (a false) (a true)) (Bool.eq_iff_iff.mpr ?_))
    rw [third,m.2.1]
    simp [flexible]
  have good (b : Bool) : install both (jobs b [] [])∈Middle.original := by
    rw [Paper.original]
    refine ⟨false,?_⟩
    rw [all_contexts,e]
    exact ⟨rfl,by simp⟩
  dsimp only
  rw [all_contexts,all_contexts,e,e]
  exact ⟨⟨good _,good _⟩,rfl,rfl,rfl,rfl,by simp [responds,lost],⟨rfl,fun _ _ => .inl rfl⟩⟩

end
end Elevator.Paper
#print axioms Elevator.Paper.batch
#print axioms Elevator.Paper.late
#print axioms Elevator.Paper.redundant_mode
#print axioms Elevator.Paper.mode_needed
