import PickMasks

/-! An explicit common frame, computable from length alone. Work
head data are zero. The first observed address is output 1 with
symbol ONE, while the second is a work address. -/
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

open Coast.Native (readNatField decodeTrialBits nativeTrialDecodeState
  trialBitLength Writable initialAddr distinctB dangerB)
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNatBits_mem_FP)

def trailer : Bits := [false,true,false,false,false,false,false,false]
def pairSlots (w : ℕ) := true :: (Nat.toBits w 1 ++ (false::(Nat.toBits w 0 ++ trailer)))
def gap (w : ℕ) := List.replicate (3*w) false ++ pairSlots w
def template (w : ℕ) := true :: false :: (Nat.toBits w 0 ++ (Nat.toBits w 1 ++ gap w))
theorem size_template (w : ℕ) : (template w).length=trialBitLength 2 w := by
  simp [template,gap,pairSlots,trailer,Nat.length_toBits,trialBitLength];omega
theorem skip (x y : Bits) (h : x.length=i) (j : ℕ) :
    (x++y).drop (i+j)=y.drop j := by rw [←h,List.drop_length_add_append]
theorem read (x y : Bits) (l : x.length=w) :
    (x++y).take w=x := by rw [List.take_append_of_le_length l.ge,List.take_of_length_le l.le]
theorem header (l : 1<w) :
    readNatField (template w) 0 2=2 ∧ readNatField (template w) 2 w=0 ∧
    readNatField (template w) (2+w) w=1 := by
  have b : 1<2^w := lt_trans l Nat.lt_two_pow_self
  refine ⟨rfl,?_,?_⟩
  · rw [readNatField,template,List.drop_succ_cons,List.drop_succ_cons,List.drop_zero,
      read _ _ (Nat.length_toBits _ _),Nat.fromBits_toBits (Nat.two_pow_pos _)]
  rw [readNatField,template,show 2+w=w+2 by omega,List.drop_succ_cons,List.drop_succ_cons]
  have k := skip (Nat.toBits w 0) (Nat.toBits w 1++gap w) (Nat.length_toBits _ _) 0
  rw [Nat.add_zero,List.drop_zero] at k
  rw [k,read _ _ (Nat.length_toBits _ _),Nat.fromBits_toBits b]

theorem shift_slots (w j : ℕ) :
    (template w).drop (2+5*w+j)=(pairSlots w).drop j := by
  rw [template,show 2+5*w+j=w+(w+(3*w+j))+2 by omega,
    List.drop_succ_cons,List.drop_succ_cons,skip _ _ (Nat.length_toBits _ _),
    skip _ _ (Nat.length_toBits _ _),gap,skip _ _ List.length_replicate]

theorem active (w : ℕ) (l : 1<w) :
    initialAddr (k:=2) w (template w) 0=Writable.out 1 ∧
    (∃ i, initialAddr (k:=2) w (template w) 1=Writable.work i) ∧
    readNatField (template w) (2+5*w+2*(w+1)) 2=1 := by
  have field (j : ℕ) : (template w)[2+5*w+j]?=(pairSlots w)[j]? := by
    have h := congrArg (fun x : Bits => x[0]?) (shift_slots w j)
    simpa only [List.getElem?_drop,Nat.add_zero] using h
  have fst : (template w)[2+5*w+0]?.getD false=true := by rw [field];rfl
  have snd : (template w)[2+5*w+1*(w+1)]?.getD false=false := by
    rw [field,one_mul,pairSlots,List.getElem?_cons_succ,
      List.getElem?_append_right (by rw [Nat.length_toBits]),Nat.length_toBits,Nat.sub_self];rfl
  have val : readNatField (template w) (2+5*w+0+1) w=1 := by
    rw [readNatField,Nat.add_zero,shift_slots,pairSlots,List.drop_succ_cons,List.drop_zero,
      read _ _ (Nat.length_toBits _ _),Nat.fromBits_toBits (lt_trans l Nat.lt_two_pow_self)]
  refine ⟨?_,?_,?_⟩
  · simp only [initialAddr,Fin.val_zero,zero_mul,fst,ite_true]
    exact congrArg Writable.out val
  · simp only [initialAddr,Fin.val_one,snd,Bool.false_eq_true,ite_false]
    exact ⟨_,rfl⟩
  rw [readNatField,shift_slots,pairSlots,show 2*(w+1)=w+((w+0)+1)+1 by omega,
    List.drop_succ_cons,skip _ _ (Nat.length_toBits _ _),List.drop_succ_cons]
  have t := skip (Nat.toBits w 0) trailer (Nat.length_toBits _ _) 0
  rw [Nat.add_zero,List.drop_zero] at t
  rw [t]
  rfl

end
end KnotRoundTrip.Next.Shore.Pick
