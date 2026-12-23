import VLUniform

/-! A genuine middle problem L. Its entire instance is m. No old
NP input occurs in either generator. Both unfoldings return to m,
have the same answer as m, and differ only in the last literal sign.
The clause stream is a literal exact-3-CNF in the library encoding. -/
namespace KnotRoundTrip.Next.Hub
open Complexity Complexity.SAT
abbrev W := List Bool
open VerifierLift.Control (label prefixCode prefix_fp prefix_len joined total_len
  exact_label witness_iff reading)
open scoped Classical
noncomputable section

def unit (b : Bool) : Clause := [⟨b,1⟩,⟨b,1⟩,⟨b,1⟩]
def stem (b : Bool) : CNF := [unit true,unit b]
def tail (s : Bool) : CNF := [[Lit.negVar 0,Lit.negVar 0,⟨s,0⟩]]
def base (b s : Bool) := stem b++tail s
def face (m : W) := pair m []
def board (L : Language) (m : W) (s : Bool) :=
  label (face m) (base (decide (m∈L)) s)
def size (m : W) := 28*m.length+82
def beforeLast (L : Language) (m : W) :=
  prefixCode (face m)++((stem (decide (m∈L))).encode++[false,false,false,true,false,false,false,true])
def erase (x : W) := pairFst (VerifierLift.Control.read x 0)

theorem shape (b s : Bool) : (base b s).Is3CNF := by
  simp [base,stem,unit,tail]

theorem typed (L : Language) (m : W) (s : Bool) :
    board L m s ∈ ThreeSAT.Syntax.language :=
  (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (exact_label _ (shape _ _))

theorem fp {L : Language} (p : L∈P) (s : Bool) : (fun m => board L m s)∈FP := by
  have a := mem_FP_comp (mem_FP_pair id_mem_FP (constFn_mem_FP [])) prefix_fp
  have d : FPPred (fun m => m∈L) := exists_decisionFn_of_mem_P p
  have b := d.ite_mem_FP (constFn_mem_FP (base true s).encode)
    (constFn_mem_FP (base false s).encode)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP a b) fun m => ?_
  by_cases t : m∈L <;> simp [board,face,joined,t]

theorem length (L : Language) (m : W) (s : Bool) :
    (board L m s).length=size m := by
  have e (i j : Bool) : (base i j).encode.length=54 := by cases i <;> cases j <;> rfl
  rw [board,total_len,e,face,pair_length,List.length_nil,size];omega

theorem ending (L : Language) (m : W) (s : Bool) :
    board L m s=beforeLast L m++[s,s,false,true,true,false] := by
  rw [board,joined,base,CNF.encode_append,beforeLast,List.append_assoc,List.append_assoc];rfl

theorem same_prefix (L : Language) (m : W) :
    let r := size m-6
    (board L m false).take r=(board L m true).take r ∧
    (board L m false)[r]?=some false ∧ (board L m true)[r]?=some true := by
  have h : (beforeLast L m).length=size m-6 := by
    have l := length L m false
    rw [ending,List.length_append,show [false,false,false,true,true,false].length=6 from rfl] at l
    omega
  dsimp only
  rw [←h,ending,ending,List.take_left,List.take_left,
      List.getElem?_append_right le_rfl,List.getElem?_append_right le_rfl,Nat.sub_self]
  exact ⟨rfl,rfl,rfl⟩

theorem erase_fp : erase∈FP := by
  have a := mem_FP_comp (mem_FP_pair id_mem_FP (constFn_mem_FP [])) VerifierLift.Control.read_fp
  refine mem_FP_of_eq (mem_FP_comp a pairFst_mem_FP) fun x => ?_
  simp only [Function.comp_apply,id_eq,VerifierLift.Control.readAt,pairFst_pair,pairSnd_pair,
    List.length_nil,erase]

theorem original (L : Language) (m : W) (s : Bool) : erase (board L m s)=m := by
  let x := board L m s
  let w := face m
  have bound : w.length≤x.length := by
    rw [show x=board L m s from rfl,length,size,show w=face m from rfl,face,pair_length,List.length_nil];omega
  have eq : w <+: VerifierLift.Control.read x 0 := by
    apply List.prefix_iff_getElem?.mpr
    intro i hi
    have t := reading [] w [] (base (decide (m∈L)) s) hi
    simp only [List.append_nil,List.nil_append,List.length_nil] at t
    have l : i<(VerifierLift.Control.read x 0).length := by
      rw [VerifierLift.Control.read,List.length_map,List.length_range];exact hi.trans_le bound
    change Assignment.get (VerifierLift.Control.read x 0) i=Assignment.get w i at t
    rw [Assignment.get,Assignment.get,List.getElem?_eq_getElem l,List.getElem?_eq_getElem hi] at t
    rw [List.getElem?_eq_getElem l]
    exact congrArg some t
  obtain ⟨u,t⟩ := eq
  change pairFst (VerifierLift.Control.read x 0)=m
  rw [←t,show w++u=pair m u by simp [w,face,pair],pairFst_pair]

theorem eval (w : W) (b s : Bool) :
    CNF.eval w (base b s)=true ↔ b=true ∧ Assignment.get w 1=true ∧
      (Assignment.get w 0=true → s=true) := by
  simp only [base,stem,tail,unit,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,
    Clause.eval,List.any_cons,List.any_nil,Lit.eval,Lit.negVar]
  generalize Assignment.get w 0=a
  generalize Assignment.get w 1=c
  cases a <;> cases c <;> cases b <;> cases s <;> decide

theorem witness (L : Language) (m : W) (s : Bool) (w : W) :
    ThreeSAT.Witness (board L m s) w ↔ w.length≤size m+1 ∧ m∈L ∧
    Assignment.get w 1=true ∧ (Assignment.get w 0=true → s=true) := by
  have a := witness_iff (shape (decide (m∈L)) s) (face m) w
  rw [eval,decide_eq_true_iff] at a
  rw [←length L m s]
  exact a

theorem same_answer (L : Language) (m : W) (s : Bool) :
    board L m s∈ThreeSAT.language ↔ m∈L := by
  rw [ThreeSAT.mem_language_iff_witness]
  refine ⟨fun ⟨w,p⟩ => ((witness L m s w).mp p).2.1,fun h => ?_⟩
  exact ⟨[false,true],(witness _ _ _ _).mpr ⟨by simp [size],h,rfl,
    fun t => False.elim (Bool.false_ne_true t)⟩⟩

end
end KnotRoundTrip.Next.Hub
