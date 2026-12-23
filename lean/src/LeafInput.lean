import LeafTicket

/-! One fixed physical query to the public gate. The legal input is
the paired P board and ticket. The ticket is the same on both sides,
so changing the order of reading that ticket cannot reveal the sign. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

def gateWord (u v : W) (d : Bool) := pair (exhibit u v d) (shared u v)
def spot (u v : W) := 2*place (stem u v).length
def accepts (D : Gate) : Language := {z | ¬D (pairFst z) (pairSnd z)=true}

theorem public_rule {D : Gate} (p : Public D) : accepts D∈P := FPPred.mem_P p.not
theorem answer_at (D : Gate) (u v : W) (d : Bool) :
    gateWord u v d∈accepts D ↔ D (exhibit u v d) (shared u v)=false := by
  change (¬ D (pairFst (pair _ _)) (pairSnd (pair _ _))=true) ↔ _
  rw [pairFst_pair,pairSnd_pair];simp

theorem pair_start (x a : W) (h : i<x.length) :
    (pair x a).take (2*i)=doubleBits (x.take i) ∧
    (pair x a)[2*i]?=x[i]? := by
  let f := doubleBits (x.take i)
  have l : f.length=2*i := by rw [show f=doubleBits (x.take i) from rfl,
    doubleBits_length,List.length_take,min_eq_left h.le]
  have r : x=x.take i++(x[i]::x.drop (i+1)) := by
    rw [←List.drop_eq_getElem_cons h,List.take_append_drop]
  have t : doubleBits x=f++(x[i]::x[i]::doubleBits (x.drop (i+1))) :=
    (congrArg doubleBits r).trans (by simp only [doubleBits,f,List.flatMap_append,
      List.flatMap_cons,List.cons_append,List.nil_append])
  have e : pair x a=f++(x[i]::x[i]::(doubleBits (x.drop (i+1))++[false,true]++a)) := by
    change doubleBits x++[false,true]++a=_
    simp only [t,List.append_assoc,List.cons_append]
  rw [e,←l,List.take_left,List.getElem?_append_right le_rfl,Nat.sub_self,
    List.getElem?_eq_getElem h];exact ⟨rfl,rfl⟩

theorem data (u v : W) (d : Bool) :
    (gateWord u v d).take (spot u v)=doubleBits (preamble++doubleBits (stem u v)) ∧
    (gateWord u v d)[spot u v]?=some d := by
  have h : place (stem u v).length < (exhibit u v d).length := by
    rw [exhibit,length_at,place];omega
  have a := pair_start _ (shared u v) h
  rw [exhibit,(prefix_at _ _).1,(prefix_at _ _).2] at a
  exact a

theorem cut_at (u v : W) : Cache.Cut (gateWord u v false) (gateWord u v true) (spot u v) := by
  have q := first_bit (stem u v)
  refine ⟨?_,(data _ _ _).1.trans (data _ _ _).1.symm,?_,
    by rw [(data _ _ _).2,(data _ _ _).2];decide⟩
  · rw [gateWord,gateWord,pair_length,pair_length,exhibit,exhibit,q.length]
  rw [gateWord,pair_length,exhibit,spot]
  have := q.lt;omega

theorem generated (u v : W) (d : Bool) :
    gateWord u v d = pair (compress (raw (stem u v) d)) (anchor (exhibit u v d)) := by
  rw [same_address,(pressed _ _).2];rfl
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
