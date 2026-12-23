import WholeBody

/-! A two-bit streaming rewrite of a re-encoded 3-CNF. This
emitter reads the present semantic column only. All occurrences
of variable names are shifted, and each pre-clause is wrapped
at BOTH ends before exact 3-CNF conversion. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

namespace Expand
variable {φ : CNF}
open TapeCuts (skip)

def token : W → W
  | [false,true] => List.replicate 12 true ++ [false,true]
  | [true,false] => Clause.encode [right] ++ [true,false] ++ Clause.encode [left]
  | z => z

def packets (x : W) : W :=
  (List.range (x.length / 2)).flatMap fun i => token ((x.drop (2*i)).take 2)

theorem packets_fp : packets ∈ FP := by
  let E := fun z => token (((pairFst z).drop (2*(pairSnd z).length)).take 2)
  have small := take_mem_FP (drop_mem_FP pairFst_mem_FP
    ((UnaryFn.const 2).mul (UnaryFn.length pairSnd_mem_FP))) (UnaryFn.const 2)
  have fe : E ∈ FP := mem_FP_of_bounded_key small (L:=2) (fun _ => List.length_take_le _ _) token
  have len := (UnaryFn.length id_mem_FP).div (UnaryFn.const 2)
  refine mem_FP_of_eq (flatMap_range_mem_FP fe len.mem_FP) fun x => ?_
  simp only [packets,E,id_eq,List.length_replicate,pairFst_pair,pairSnd_pair]

theorem step (a b : Bool) (x : W) :
    packets (a :: b :: x) = token [a,b] ++ packets x := by
  unfold packets
  rw [show (a::b::x).length / 2 = x.length / 2 + 1 by simp;omega,List.range_succ_eq_map,
    List.flatMap_cons,List.flatMap_map]
  refine congrArg (token [a,b] ++ ·) ?_
  apply congrArg (fun f : ℕ → W => (List.range (x.length/2)).flatMap f)
  funext i
  simp only [Nat.mul_succ,List.drop_succ_cons]

private theorem doubled (d x : W) :
    packets (doubleBits d ++ x) = doubleBits d ++ packets x := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    rw [doubleBits_cons,List.cons_append,List.cons_append,step,ih]
    cases a <;> rfl

private theorem shifted (a : Lit) :
    doubleBits (a.mapVar (·+6)).encodeRaw =
      doubleBits a.encodeRaw ++ List.replicate 12 true := by
  simp only [Lit.encodeRaw,Lit.mapVar,Unary.encode,doubleBits_cons,doubleBits_replicate_true,
    Nat.mul_add,List.cons_append]
  rw [List.replicate_add]

private theorem rewrite_clause (c : Clause) (x : W) :
    packets (Clause.encode c ++ x) = (Clause.mapVar (·+6) c).encode ++ packets x := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [Clause.encode_cons,List.append_assoc,List.append_assoc,doubled]
    change doubleBits a.encodeRaw ++ packets (false::true::(Clause.encode c ++ x)) = _
    rw [step,ih]
    change _ = Clause.encode (a.mapVar (·+6) :: Clause.mapVar (·+6) c) ++ packets x
    rw [Clause.encode_cons,shifted]
    simp only [List.append_assoc]
    rfl


def stream (x : W) := Clause.encode [left]++packets x
def print (x : W) := (stream x).take ((stream x).length-(Clause.encode [left]).length)
theorem print_fp : print∈FP := by
  have t : stream∈FP := Cobham.appendFn_mem_FP (constFn_mem_FP _) packets_fp
  exact take_mem_FP t ((UnaryFn.length t).sub (UnaryFn.const _))

theorem end_lit (c : Clause) (l : Lit) :
    Clause.encode (c++[l])=c.encode++Clause.encode [l] := by
  induction c with
  | nil => rfl
  | cons a w ih => simp only [List.cons_append,Clause.encode_cons,ih,List.append_assoc]
theorem first_lit (c : Clause) (l : Lit) :
    Clause.encode (l::c)=Clause.encode [l]++c.encode := by
  simp only [Clause.encode_cons,Clause.encode_nil,List.append_nil]

theorem written (φ : CNF) :
    Clause.encode [left]++packets φ.encode=(family φ).encode++Clause.encode [left] := by
  induction φ with
  | nil => rfl
  | cons c t ih =>
    change _=CNF.encode (guard c::family t)++_
    rw [CNF.encode_cons,CNF.encode_cons,List.append_assoc c.encode,rewrite_clause]
    change Clause.encode [left]++((Clause.mapVar (·+6) c).encode++packets (true::false::CNF.encode t))=_
    rw [step,guard,first_lit (Clause.mapVar (·+6) c++[right]) left,end_lit,
      show token [true,false]=Clause.encode [right]++[true,false]++Clause.encode [left] from rfl]
    simp only [List.append_assoc,ih]
theorem output (φ : CNF) : print φ.encode=(family φ).encode := by
  rw [print,stream,written,List.length_append,Nat.add_sub_cancel,List.take_left]

theorem counter (φ : CNF) : ThreeSAT.reduction (family φ).encode=(core φ).encode := by
  rw [ThreeSAT.reduction,CNF.decode?_encode]
  cases φ with
  | nil => rfl
  | cons c t =>
    have n : 6≤(family (c::t)).encode.length+1 := by
      change 6≤(CNF.encode (guard c::family t)).length+1
      rw [CNF.encode_cons,List.length_append,List.length_append,guard,first_lit,
        List.length_append,show (Clause.encode [left]).length=10 from rfl];omega
    rw [core,start,max_eq_right n]
theorem core_fp : (fun z => (core (challenge z)).encode)∈FP := by
  have t := mem_FP_comp (mem_FP_comp challenge_fp print_fp) ThreeSAT.reduction_mem_FP
  refine mem_FP_of_eq t fun z => ?_
  simp only [Function.comp_apply,output,counter]
end Expand
end
end KnotRoundTrip.Next.Overall
