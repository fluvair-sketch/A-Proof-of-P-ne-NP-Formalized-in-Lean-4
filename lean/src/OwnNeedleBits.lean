import OwnNeedleBlocks
import Mathlib.Data.List.Basic

/-! The shared reference string has the selected circuit's gate-count header.
    Replacing one true by false in a unary field gives its entire encoded circuit. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.CircuitCode
noncomputable section

def blank (C D : RawCircuit) (s d : ℕ) :=
  NatCode.encode (C.length+(3*d+1)+D.length) ++ C.flatMap RawGate.encode ++
    (pile s d).flatMap RawGate.encode ++ D.flatMap RawGate.encode

def place (C D : RawCircuit) (s d j i : ℕ) :=
  (NatCode.encode (C.length+(3*d+1)+D.length)).length +
    (C.flatMap RawGate.encode).length + loc s j i

private def front (i : ℕ) := [true,false,false] ++ List.replicate i true

private def back (s i : ℕ) :=
  NatCode.encode (2*s-1-i) ++ [true,true,true] ++ NatCode.encode s ++
    [false,false,false,true] ++ NatCode.encode (2*s-1) ++ NatCode.encode (2*s) ++
    (off s).encode

private theorem picked_bits (s i : ℕ) :
    (picked s i).flatMap RawGate.encode = front i ++ false :: back s i := by
  simp [picked,front,back,off,RawGate.encode,RawGate.opBit,NatCode.encode,List.append_assoc]

private theorem plain_bits (s i : ℕ) (hi : i<s) :
    (plain s).flatMap RawGate.encode = front i ++ true :: back s i := by
  have split (t : List Bool) :
      List.replicate i true ++ true :: (List.replicate (2*s-1-i) true ++ t) =
        List.replicate (2*s) true ++ t := by
    rw [← List.cons_append,← List.replicate_succ,← List.append_assoc,← List.replicate_add,
      show i+(2*s-1-i+1) = 2*s by omega]
  have last (t : List Bool) : true :: (List.replicate (2*s-1) true ++ t) =
      List.replicate (2*s) true ++ t := by
    rw [← List.cons_append,← List.replicate_succ,show 2*s-1+1=2*s by omega]
  have three : List.replicate (s+3) true = true :: true :: true :: List.replicate s true := rfl
  simp [plain,front,back,off,RawGate.encode,RawGate.opBit,NatCode.encode,List.append_assoc,
    three,split,last]

private theorem plain_width (s : ℕ) : ((plain s).flatMap RawGate.encode).length = 11*s+18 := by
  simp [plain,off,RawGate.encode,NatCode.encode]
  omega

theorem pile_width (s j : ℕ) :
    ((pile s j).flatMap RawGate.encode).length = (11*s+18)*j := by
  induction j with
  | zero => simp [pile]
  | succ j ih =>
    rw [pile,List.replicate_succ,List.flatten_cons,List.flatMap_append,List.length_append,
      plain_width,Nat.mul_succ]
    exact (congrArg (fun n => 11*s+18+n) ih).trans (Nat.add_comm _ _)

private theorem pile_split (s d j : ℕ) (hj : j<d) :
    pile s d = pile s j ++ plain s ++ pile s (d-j-1) := by
  calc
    pile s d = pile s (j+1+(d-j-1)) := congrArg (pile s) (by omega)
    _ = _ := by
      rw [pile,List.replicate_add,List.flatten_append,List.replicate_succ',List.flatten_append]
      simp [pile]

private theorem single (A B : List Bool) :
    (A ++ false :: B).length = (A ++ true :: B).length ∧
    (A ++ false :: B)[A.length]? = some false ∧
    (A ++ true :: B)[A.length]? = some true ∧
    ∀ k : ℕ, k ≠ A.length → (A ++ false :: B)[k]? = (A ++ true :: B)[k]? := by
  refine ⟨by simp,by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl,
    by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl,?_⟩
  intro k hk
  by_cases lt : k < A.length
  · rw [List.getElem?_append_left lt,List.getElem?_append_left lt]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt lt),
      List.getElem?_append_right (Nat.le_of_not_lt lt),
      show k-A.length = (k-A.length-1)+1 by omega]
    rfl

theorem bits (C D : RawCircuit) (s d j i : ℕ) (_hs : 4≤s) (hj : j<d) (hi : i<s) :
    (C++blocks s d j i++D).encode.length = (blank C D s d).length ∧
    (C++blocks s d j i++D).encode[place C D s d j i]? = some false ∧
    (blank C D s d)[place C D s d j i]? = some true ∧
    ∀ k : ℕ, k ≠ place C D s d j i →
      (C++blocks s d j i++D).encode[k]? = (blank C D s d)[k]? := by
  let A := NatCode.encode (C.length+(3*d+1)+D.length) ++ C.flatMap RawGate.encode ++
    (pile s j).flatMap RawGate.encode ++ front i
  let B := back s i ++ (pile s (d-j-1)).flatMap RawGate.encode ++ D.flatMap RawGate.encode
  have index : place C D s d j i = A.length := by
    simp only [A,place,front,loc,List.length_append,pile_width,List.length_replicate,
      List.length_cons,List.length_nil]
    omega
  have selected : (C++blocks s d j i++D).encode = A ++ false :: B := by
    rw [RawCircuit.encode,List.length_append,List.length_append,block_length s d j i hj]
    simp only [A,B,blocks,List.flatMap_append,picked_bits,List.append_assoc,List.cons_append]
  have ordinary : blank C D s d = A ++ true :: B := by
    rw [blank,pile_split s d j hj]
    simp only [A,B,List.flatMap_append,plain_bits s i hi,List.append_assoc,List.cons_append]
  rw [index,selected,ordinary]
  exact single A B

theorem place_inj (C D : RawCircuit) (s d : ℕ) {j i j' i' : ℕ}
    (hi : i<s) (hi' : i'<s) (eq : place C D s d j i = place C D s d j' i') :
    j=j' ∧ i=i' := by
  have h := Nat.add_left_cancel eq
  unfold loc at h
  rcases lt_trichotomy j j' with lt|same|gt
  · have sep := Nat.mul_le_mul_left (11*s+18) (show j+1 ≤ j' from lt)
    rw [Nat.mul_succ] at sep
    omega
  · subst j'
    exact ⟨rfl,by omega⟩
  · have sep := Nat.mul_le_mul_left (11*s+18) (show j'+1 ≤ j from gt)
    rw [Nat.mul_succ] at sep
    omega

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.bits
#print axioms CoastlineQ.Own.Needle.place_inj
