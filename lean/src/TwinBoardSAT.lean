import HubBoard
import FixedHardness
import CodeWindows

/-! Fixed NP-complete middle problem. Both directions are generated
from its entire CNF instance m, without first deciding membership,
without a stored model, and without access to a former input. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Hub (erase face base)
open VerifierLift.Control (label prefixCode prefix_fp prefix_len joined total_len
  exact_label witness_iff reading)
open scoped Classical
noncomputable section
variable {m : W} {φ : CNF}

def core (m : W) := CodeWindows.shift 2 (ThreeSAT.reduction m)
def text (m : W) (s : Bool) :=
  prefixCode (face m) ++ (core m ++ (base true s).encode)
def body (φ : CNF) (s : Bool) := φ.mapVar (·+2) ++ base true s
def size (m : W) := 14*(face m).length+(core m).length+54
def beforeSign (m : W) := prefixCode (face m)++(core m++
  ((Hub.stem true).encode++[false,false,false,true,false,false,false,true]))

theorem quick (s : Bool) : (fun m => text m s)∈FP := by
  have header := mem_FP_comp (mem_FP_pair id_mem_FP (constFn_mem_FP [])) prefix_fp
  have payload : core∈FP := CodeWindows.shift_fp (UnaryFn.const 2) ThreeSAT.reduction_mem_FP
  have out := Cobham.appendFn_mem_FP header
    (Cobham.appendFn_mem_FP payload (constFn_mem_FP (base true s).encode))
  exact out

theorem writes (e : ThreeSAT.reduction m=φ.encode) (s : Bool) :
    text m s=label (face m) (body φ s) := by
  rw [text,core,e,CodeWindows.shift_formula,body,joined,CNF.encode_append]

theorem well (h : φ.Is3CNF) (s : Bool) : (body φ s).Is3CNF := by
  intro c u
  exact (List.mem_append.mp u).elim ((h.mapVar (·+2)) _) (Hub.shape _ _ _)

theorem typed (m : W) (s : Bool) : text m s∈ThreeSAT.Syntax.language := by
  obtain ⟨φ,e,h⟩ := Lift.canonical m
  rw [writes e]
  exact (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (exact_label _ (well h _))

theorem length (m : W) (s : Bool) : (text m s).length=size m := by
  rw [text,List.length_append,prefix_len,List.length_append,
    show (base true s).encode.length=54 by cases s <;> rfl,size];omega
theorem shorter (m : W) (s : Bool) : m.length<(text m s).length := by
  rw [length,size,face,pair_length,List.length_nil];omega
theorem last (m : W) (s : Bool) :
    text m s=beforeSign m++[s,s,false,true,true,false] := by
  rw [text,beforeSign,base,CNF.encode_append]
  simp only [List.append_assoc];rfl

theorem equal_until (m : W) :
    let r := size m-6
    (text m false).take r=(text m true).take r ∧
    (text m false)[r]?=some false ∧ (text m true)[r]?=some true := by
  have h : (beforeSign m).length=size m-6 := by
    have l := length m false
    rw [last,List.length_append,show [false,false,false,true,true,false].length=6 from rfl] at l
    omega
  dsimp only
  rw [←h,last,last,List.take_left,List.take_left,
      List.getElem?_append_right le_rfl,List.getElem?_append_right le_rfl,Nat.sub_self]
  exact ⟨rfl,rfl,rfl⟩
theorem different (m : W) : text m false≠text m true := by
  intro h
  have z := (equal_until m).2.1
  rw [h,(equal_until m).2.2] at z;contradiction

theorem restore (m : W) (φ : CNF) : erase (label (face m) φ)=m := by
  let x := label (face m) φ
  let w := face m
  have bound : w.length≤x.length := by
    change w.length≤(label w φ).length
    rw [total_len];omega
  have eq : w <+: VerifierLift.Control.read x 0 := by
    apply List.prefix_iff_getElem?.mpr
    intro i hi
    have t := reading [] w [] φ hi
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


theorem recovers (m : W) (s : Bool) : erase (text m s)=m := by
  obtain ⟨φ,e,_⟩ := Lift.canonical m
  rw [writes e,restore]
end
end KnotRoundTrip.Next.Twin
