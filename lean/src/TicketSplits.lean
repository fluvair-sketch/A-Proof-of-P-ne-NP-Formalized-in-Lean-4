import SlotResult
import ExpoDensity

/-! Every raw non-fallback candidate has a unique split into
payload, one of TWO stops (01 or 10), and an unrestricted suffix.
The original decoder pairFst stops at either unequal pair. -/
namespace KnotRoundTrip.Next.Tickets
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span payload SAT3)
open Thread (candidate best)
open Positive.Lap (losses in_losses miss solved probe)
open SlotSpace (root)
open scoped Classical
noncomputable section
variable {x a v y : W}

def rest (x v : W) := span x - (2*v.length+3)
def copies (x v : W) := (univ : Finset Bool) ×ˢ Expo.widthSet (rest x v)
def showAt (v : W) (p : Bool × W) : W :=
  true :: (doubleBits v ++ p.1 :: (!p.1) :: p.2)

theorem decode (v : W) (p : Bool × W) : payload (showAt v p)=v := by
  change pairFst (doubleBits v ++ p.1 :: (!p.1) :: p.2)=v
  induction v with
  | nil => rcases p with ⟨(_|_),w⟩ <;> rfl
  | cons b v ih =>
    cases b <;> rw [doubleBits_cons,List.cons_append,List.cons_append,pairFst,ih]

theorem unique (v : W) : Function.Injective (showAt v) := by
  intro p q e
  have h := List.append_cancel_left (List.cons.inj e).2
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj (List.cons.inj h).2).2

theorem size (v : W) (p : Bool × W) :
    (showAt v p).length=2*v.length+3+p.2.length := by simp [showAt];omega

theorem stopped (w : W) (l : 2*(pairFst w).length+2≤w.length) :
    ∃ b : Bool, ∃ u : W, w=doubleBits (pairFst w) ++ b::(!b)::u := by
  induction w using pairFst.induct with
  | case1 z ih =>
    rw [pairFst,List.length_cons,List.length_cons,List.length_cons] at l
    obtain ⟨b,u,r⟩ := ih (by omega)
    refine ⟨b,u,?_⟩
    rw [pairFst,doubleBits_cons,List.cons_append,List.cons_append]
    exact congrArg (List.cons false) (congrArg (List.cons false) r)
  | case2 z ih =>
    rw [pairFst,List.length_cons,List.length_cons,List.length_cons] at l
    obtain ⟨b,u,r⟩ := ih (by omega)
    refine ⟨b,u,?_⟩
    rw [pairFst,doubleBits_cons,List.cons_append,List.cons_append]
    exact congrArg (List.cons true) (congrArg (List.cons true) r)
  | case3 w no0 no1 =>
    rcases w with _|⟨b,_|⟨c,u⟩⟩
    · simp at l
    · simp at l
    cases b <;> cases c
    · exact (no0 u rfl).elim
    · exact ⟨false,u,rfl⟩
    · exact ⟨true,u,rfl⟩
    exact (no1 u rfl).elim

theorem budget (p : ThreeSAT.Witness x v) :
    2*v.length+3≤span x ∧ rest x v=2*(x.length+1-v.length)+1 := by
  have h := ThreeSAT.witness_length_le _ _ p
  unfold rest span;omega

theorem positive (x a : W) :
    a∈losses Positive.self x ↔ a.length=span x ∧ Shores.side a=true ∧
      ThreeSAT.Witness x (payload a) := by
  have h : x∉solved Positive.self := mt (Positive.self_test _ _).mp (Positive.Lap.outside _)
  rw [in_losses,miss,and_iff_left h,SlotSpace.witness]
  constructor
  · exact fun ⟨t,n⟩ => ⟨t.1,t.2.resolve_left n⟩
  rintro ⟨l,p,k⟩
  exact ⟨⟨l,.inr ⟨p,k⟩⟩,fun e => by rw [e,root,Shores.repeated_side] at p;contradiction⟩

theorem split (p : a∈losses Positive.self x) :
    ∃ r∈copies x (payload a), showAt (payload a) r=a := by
  obtain ⟨l,h,v⟩ := (positive x a).mp p
  have t := (budget v).1
  cases a with
  | nil => simp [span] at l
  | cons b w =>
    change b=true at h;subst b
    change 2*(pairFst w).length+3≤span x at t
    rw [List.length_cons] at l
    obtain ⟨c,u,z⟩ := stopped w (by omega)
    have e : showAt (payload (true::w)) (c,u)=true::w := congrArg (List.cons true) z.symm
    have m := size (payload (true::w)) (c,u)
    rw [e,List.length_cons] at m
    refine ⟨(c,u),mem_product.mpr ⟨mem_univ _,Expo.mem.mpr ?_⟩,e⟩
    change u.length=span x-(2*(pairFst w).length+3)
    change w.length+1=2*(pairFst w).length+3+u.length at m
    omega

theorem ready (v : W) (p : ThreeSAT.Witness x v) (r : Bool × W) (h : r∈copies x v) :
    showAt v r∈losses Positive.self x := by
  have q := Expo.mem.mp (mem_product.mp h).2
  have t := (budget p).1
  rw [positive,size,q,decode]
  exact ⟨by unfold rest;omega,rfl,p⟩

end
end KnotRoundTrip.Next.Tickets
