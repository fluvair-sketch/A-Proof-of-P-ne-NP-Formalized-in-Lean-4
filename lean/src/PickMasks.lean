import PickClock

/-! A genuine Q packet has 2^m in-budget failing codes with pairwise
disjoint sets of failing rows. The only old formula information used
by the second stage is available in its public support column. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF}

open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped ContinuousMap
variable {s c z : Bits} {a b : TotalAssignment} {p q : Space}

def pins (x : Bits) (j : ℕ) : Block :=
  let p : Lit := ⟨Assignment.get x j,j⟩
  ⟨p,p,p⟩
def badge (x : Bits) := (circuit (pins x) x.length).encode
def accepts (x : Bits) (r : Bits) := failed x.length (badge x) r
def letters (n : ℕ) (r : Bits) := (r.drop 3).take n
def fixedFrame (n : ℕ) (s : Bits) (x : Bits) :=
  splice (arity n) s (false :: (x++List.replicate (arity n-1-n) false))

theorem within (x : Bits) : bounded (pins x) x.length x.length := by
  intro j g l h
  simp [Block.clause,pins] at h
  subst l;exact g.le

theorem locks (x y : Bits) :
    satisfies (pins x) x.length y ↔ ∀ i<x.length, Assignment.get y i=Assignment.get x i := by
  simp [satisfies,pins,Block.clause,Clause.eval,Lit.eval]

theorem location (s : accepts x r) :
    ∃ t, terminal x.length r t ∧
      ∀ i<x.length, Assignment.get (reading (arity x.length) t) i=Assignment.get x i := by
  obtain ⟨t,v,w⟩ := (unroll (measured (within x)).2.2 r).mp s.2
  exact ⟨t,v,(locks _ _).mp w⟩

theorem prints (x : Bits) (u : shell x.length s) : accepts x (fixedFrame x.length s x) := by
  let n := x.length
  let y := x++List.replicate (arity n-1-n) false
  have v := room n
  have l : y.length=arity n-1 := by simp [y,n,show x.length+1<arity x.length from v];unfold n at v;omega
  have m : (false::y).length=arity n := by rw [List.length_cons,l];omega
  have b := Nat.fromBits_lt_pow_length y
  rw [l] at b
  have d : Nat.fromBits (false::y)=Nat.fromBits y := by simp [Nat.fromBits]
  have f : Nat.fromBits (false::y)≤deadline (desc n) := d.trans_le b.le
  obtain ⟨i,g⟩ := patch u m f
  refine ⟨i,(unroll (measured (within x)).2.2 _).mpr ⟨_,g,(locks _ _).mpr ?_⟩⟩
  have h := Nat.toBits_fromBits (false::y)
  rw [m] at h
  rw [reading,h,List.drop_succ_cons,List.drop_zero]
  exact fun i _ => Assignment.get_append_replicate_false _ _ _

theorem returned (v : accepts x r) : letters x.length r=x := by
  obtain ⟨t,⟨m,u,z,d,_,_⟩,k⟩ := location v
  have b := room x.length
  have h := v.1
  rw [show Shore.width (page x.length)=Coast.Native.trialBitLength 2 (arity x.length)
    from shape _,Coast.Native.trialBitLength] at h
  have g : ((r.drop 2).take (arity x.length)).length=arity x.length := by
    rw [List.length_take,List.length_drop];omega
  have c := Nat.toBits_fromBits ((r.drop 2).take (arity x.length))
  rw [g] at c
  have a : t=Nat.fromBits ((r.drop 2).take (arity x.length)) :=
    (Coast.Native.forbid_fields _ _ _ _ _ _ d).1
  rw [a,reading,c] at k
  refine List.ext_getElem (by rw [letters,List.length_take,List.length_drop];omega) ?_
  intro i l p
  have w := k i p
  simp only [Assignment.get,List.getElem?_drop,List.getElem?_take,
    ite_eq_left (show 1+i<arity x.length by omega)] at w
  have q : 3+i<r.length := by omega
  rw [show 2+(1+i)=3+i by omega,List.getElem?_eq_getElem q,List.getElem?_eq_getElem p] at w
  simpa only [letters,List.getElem_take,List.getElem_drop,Option.getD_some] using w

theorem fixed_cost (x : Bits) : fit x.length (badge x) ∧ ¬honest x.length (badge x) := by
  obtain ⟨s,h⟩ := frames x.length
  have p := prints x h
  exact ⟨(measured (within x)).2.1,fun q => p.2 ((applies _ _ _).mp (q _ p.1)).2⟩

theorem badges : badge∈FP := by
  have a := signs (p:=fun z => (pins (pairFst z) (pairSnd z).length).first) UnaryFn.index
    (FPPred.getBit pairFst_mem_FP UnaryFn.index)
  have e : Written (fun z => piece (pins (pairFst z) (pairSnd z).length)) :=
    a.either (a.either a)
  exact (all (f:=pins) e (UnaryFn.length id_mem_FP)).code clock

end
end KnotRoundTrip.Next.Shore.Pick
