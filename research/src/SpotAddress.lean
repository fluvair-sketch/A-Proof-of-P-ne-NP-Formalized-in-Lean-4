import SpotK15

/-! Transport REAL noncanonical addresses, not only the canonical
witness names. At the delimiter, keep *all* remaining bits verbatim.
This gives a single FP involution over the whole address space. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Shores (span side payload)
open Thread (candidate)
open scoped Classical
noncomputable section

def tailBits (u : W) := u.drop (2*(pairFst u).length)
def alter (s : Bool) (u : W) := doubleBits (turn s (pairFst u)) ++ tailBits u
def permute (s : Bool) (a : W) := a.take 1 ++ alter s (a.drop 1)

theorem factor (u : W) :
    doubleBits (pairFst u) ++ tailBits u=u ∧ pairFst (tailBits u)=[] := by
  induction u using pairFst.induct with
  | case1 u ih =>
    simp only [tailBits,pairFst,List.length_cons,Nat.mul_succ,List.drop_succ_cons,doubleBits_cons,
      List.cons_append]
    exact ⟨congrArg (fun w => false::false::w) ih.1,ih.2⟩
  | case2 u ih =>
    simp only [tailBits,pairFst,List.length_cons,Nat.mul_succ,List.drop_succ_cons,doubleBits_cons,
      List.cons_append]
    exact ⟨congrArg (fun w => true::true::w) ih.1,ih.2⟩
  | case3 u h k =>
    have r : pairFst u=[] := by rw [pairFst] <;> assumption
    simp only [tailBits,r,List.length_nil,mul_zero,List.drop_zero]
    exact ⟨rfl,True.intro⟩

theorem read_all (w u : W) : pairFst (doubleBits w++u)=w++pairFst u := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> rw [doubleBits_cons,List.cons_append,List.cons_append,pairFst,ih,List.cons_append]

theorem change (s : Bool) (u : W) :
    pairFst (alter s u)=turn s (pairFst u) ∧ tailBits (alter s u)=tailBits u ∧
    (alter s u).length=u.length ∧ alter s (alter s u)=u := by
  have h : pairFst (alter s u)=turn s (pairFst u) := by
    rw [alter,read_all,(factor u).2,List.append_nil]
  have t : tailBits (alter s u)=tailBits u := by
    rw [tailBits,h,←doubleBits_length,alter,List.drop_left]
  have e := congrArg List.length (factor u).1
  rw [List.length_append,doubleBits_length] at e
  refine ⟨h,t,?_,?_⟩
  · rw [alter,List.length_append,doubleBits_length,(encode_turn _ _).2.2];exact e
  rw [alter,h,t,(encode_turn _ _).2.1];exact (factor u).1

theorem properties (s : Bool) (a : W) :
    (permute s a).length=a.length ∧ side (permute s a)=side a ∧
    payload (permute s a)=turn s (payload a) ∧ permute s (permute s a)=a := by
  cases a with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons b a =>
    have k (v : W) : permute s (b::v)=b::alter s v := rfl
    rw [k,k,(change s a).2.2.2]
    exact ⟨congrArg Nat.succ (change s a).2.2.1,rfl,(change s a).1,rfl⟩

theorem permute_fp (s : Bool) : permute s∈FP := by
  have p := drop_mem_FP id_mem_FP (UnaryFn.const 1)
  have t := drop_mem_FP p ((UnaryFn.const 2).mul (UnaryFn.length Shape.payload_fp))
  have w := mem_FP_comp (mem_FP_comp Shape.payload_fp (turn_fp s)) Shape.double_fp
  have c := Cobham.appendFn_mem_FP (take_mem_FP id_mem_FP (UnaryFn.const 1))
    (Cobham.appendFn_mem_FP w t)
  exact c

theorem aligned (s : Bool) (z : W) : span (text z)=span (emit s z) := by
  rw [span,span,unchanged]

theorem positive_address (s : Bool) (z a : W) :
    ((permute s a).length=span (text z) ∧ side (permute s a)=true ∧
        ThreeSAT.Witness (text z) (payload (permute s a))) ↔
    (a.length=span (emit s z) ∧ side a=true ∧ ThreeSAT.Witness (emit s z) (payload a)) := by
  obtain ⟨l,h,t,_⟩ := properties s a
  rw [l,h,t,aligned,same_answer]

end
end KnotRoundTrip.Next.Spot
