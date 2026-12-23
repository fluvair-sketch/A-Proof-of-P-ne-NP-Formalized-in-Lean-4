import LiftFrame

/-! Each of the 64 subsets of six layouts may be asked as a Boolean
question. Neither the layout nor the answer enters the compiler. -/
namespace Elevator
open Complexity LivePairs FixedTests SecondExchange
open BarrierRoundTrip
open scoped Classical
noncomputable section

def slot (i : Id) (z : W) := match i with
  | none => pairFst (pairSnd z)
  | some j => (read_code_fp j).choose (pairSnd (pairSnd z))
def source (z : W) := pairFst (pairFst z)
theorem source_fp : source ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
theorem slot_fp (i : Id) : slot i ∈ FP := by
  cases i with
  | none => exact mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  | some j =>
    exact mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) (read_code_fp j).choose_spec.1

theorem at_slot (q : Query) (a : SecondExchange.Board 5) (i : Id) :
    slot i (wire (packed q) a)=a i := by
  cases i with
  | none => simp only [slot,wire,pairSnd_pair,pairFst_pair]
  | some j =>
    simp only [slot,wire,pairSnd_pair]
    exact (read_code_fp j).choose_spec.2 _

def span (u : W) := 4*(u.length/4)
def record (u : W) := pairFst ((unroll u).drop 6)
def question (i : Id) (u : W) := (unroll u)[(idx i).val]?.getD false
def bit (u : W) := u[span u]?.getD false
def sealBit (u : W) := u[span u+1]?.getD false
def extension (b : Spec) (z : W) (d c : Bool) := frame b z ++ [d,c]

theorem head (b : Spec) (z : W) (d c : Bool) :
    span (extension b z d c) = (frame b z).length := by
  rw [span,extension,List.length_append,frame,BalancedBlock.length]
  simp only [List.length_cons,List.length_nil];omega

theorem peel (b : Spec) (z : W) (d c : Bool) :
    unroll (extension b z d c)=request b z := by
  have len : (extension b z d c).length / 4 = (frame b z).length/4 := by
    have h := head b z d c;unfold span at h;omega
  rw [← decode (request b z)]
  change unroll (extension b z d c) = unroll (frame b z)
  rw [unroll,unroll,len]
  have byIndex {l : List ℕ} {f g : ℕ → W} (h : ∀ i∈l, f i=g i) :
      l.flatMap f=l.flatMap g := by
    induction l with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,List.flatMap_cons,h i List.mem_cons_self,ih (fun j t =>
        h _ (List.mem_cons_of_mem _ t))]
  apply byIndex
  intro j hj
  have lt := List.mem_range.mp hj
  rw [extension,List.getElem?_append_left (by omega)]

theorem front (b : Spec) (z : W) (d c : Bool) :
    record (extension b z d c)=z ∧ bit (extension b z d c)=d ∧
    sealBit (extension b z d c)=c ∧
    ∀ i, question i (extension b z d c)=ask b i := by
  refine ⟨?_,?_,?_,fun i => ?_⟩
  · have e := List.drop_left (l₁:=List.ofFn b) (l₂:=pad z)
    rw [List.length_ofFn] at e
    rw [record,peel,request,e,pad,pairFst_pair]
  · rw [bit,head,extension,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  · rw [sealBit,head,extension,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];rfl
  · have small : (idx i).val < (List.ofFn b).length := by rw [List.length_ofFn];exact (idx i).isLt
    rw [question,peel,request,List.getElem?_append_left small,List.getElem?_eq_getElem small,
      List.getElem_ofFn];rfl

def passes (u : W) := sealBit u=true ∧ ∃ i : Id, question i u=bit u ∧
  yes (source (record u),slot i (record u))
def family : Language := {w | passes (pairSnd w)}

theorem reduction (q : Query) (a : SecondExchange.Board 5) (j : Id) (win : sole q a j)
    (b : Spec) (d c : Bool) :
    pair [] (extension b (wire (packed q) a) d c) ∈ family ↔ c=true ∧ d=ask b j := by
  let z := wire (packed q) a
  have r := front b z d c
  have orig : source z=q.1 := by simp [source,z,wire,packed]
  change passes (pairSnd (pair [] (extension b z d c))) ↔ _
  unfold sole at win
  simp only [pairSnd_pair,passes,r.1,r.2.1,r.2.2.1,r.2.2.2,orig,z,at_slot,win]
  exact and_congr_right fun _ => ⟨fun ⟨i,h,e⟩ => e ▸ h.symm,fun e => ⟨_,e.symm,rfl⟩⟩

theorem family_np : family ∈ NP := by
  let u := fun z => pairSnd (pairFst z)
  let V : Language := {z | sealBit (u z)=true ∧ ∃ i : Id, question i (u z)=bit (u z) ∧
    Follow.Ext (source (record (u z)),slot i (record (u z))) (pairSnd z)}
  have hu : u ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have raw := mem_FP_comp hu unroll_fp
  have g : (fun z => record (u z)) ∈ FP :=
    mem_FP_comp (drop_mem_FP raw (UnaryFn.const 6)) pairFst_mem_FP
  have w := mem_FP_comp g source_fp
  have m : UnaryFn (fun z => span (u z)) :=
    (UnaryFn.const 4).mul ((UnaryFn.length hu).div (UnaryFn.const 4))
  have eq (i : Id) : FPPred (fun z => question i (u z)=bit (u z)) :=
    (Board.eq_fp (getBit_mem_FP raw (UnaryFn.const (idx i).val)) (getBit_mem_FP hu m)).of_iff
      fun z => by simp only [List.cons.injEq,and_true,question,bit,Function.comp_apply]
  have quick : V ∈ P := by
    apply FPPred.mem_P
    exact (FPPred.getBit hu (m.add (UnaryFn.const 1))).and (Context.finite_any fun i =>
      (eq i).and (Board.ext_fp w (mem_FP_comp g (slot_fp i)) pairSnd_mem_FP))
  have recd : (fun z => record (pairSnd z)) ∈ FP :=
    mem_FP_comp (drop_mem_FP (mem_FP_comp pairSnd_mem_FP unroll_fp)
      (UnaryFn.const 6)) pairFst_mem_FP
  have formula := mem_FP_comp recd source_fp
  obtain ⟨p,lim⟩ := Cobham.output_length_poly_of_mem_FP formula
  have e : family=polyExistsLang (p+1) V := by
    ext t
    simp only [family,passes,Set.mem_ofPred_eq,mem_polyExistsLang,V,u,pairFst_pair,pairSnd_pair]
    constructor
    · rintro ⟨on,i,read,v,cert,pre⟩
      refine ⟨v,?_,on,i,read,cert,pre⟩
      rw [Polynomial.eval_add,Polynomial.eval_one]
      exact (SAT.ThreeSAT.witness_length_le _ _ cert).trans (Nat.succ_le_succ (lim t))
    · rintro ⟨v,_,on,i,read,cert,pre⟩
      exact ⟨on,i,read,v,cert,pre⟩
  rw [e];exact exists_bound _ quick
end
end Elevator
#print axioms Elevator.front
#print axioms Elevator.reduction
#print axioms Elevator.family_np
