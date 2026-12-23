import OwnNeedleFlat
import OwnNeedleBits

/-! Two gates in both readings. The baseline is the encoding of
the actual unswitched circuit, with the same gate-count prefix.
One zero inside the first unary reference selects a payload bit. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native (Bits)
open Needle (data Fires Flat)
open scoped Classical
noncomputable section

def plain (s : ℕ) : RawCircuit :=
  [⟨.and,2*s,2,false,false⟩,⟨.and,2*s-3,s,true,true⟩]

def picked (s i : ℕ) : RawCircuit :=
  [⟨.and,i,2*s-1-i,false,false⟩,⟨.and,2*s,s,true,false⟩]

def pile (s d : ℕ) : RawCircuit := (List.replicate d (plain s)).flatten

def blocks (s d j i : ℕ) : RawCircuit :=
  pile s j ++ picked s i ++ pile s (d-j-1)

def loc (s j i : ℕ) := (5*s+9)*j+3+i

def place (C D : RawCircuit) (s d j i : ℕ) :=
  (NatCode.encode (C.length+2*d+D.length)).length +
    (C.flatMap RawGate.encode).length + loc s j i

def pulse (d j : ℕ) (b : Bool) :=
  List.replicate (2*j) false ++ [b,true] ++ List.replicate (2*(d-j-1)) false

theorem pile_length (s d : ℕ) : (pile s d).length = 2*d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pile,List.replicate_succ,List.flatten_cons,List.length_append]
    change 2+(pile s d).length = _
    rw [ih]
    omega

theorem block_length (s d j i : ℕ) (h : j < d) : (blocks s d j i).length = 2*d := by
  simp only [blocks,List.length_append,pile_length,picked,List.length_cons,List.length_nil]
  omega

theorem pulse_size (d j : ℕ) (h : j < d) (b : Bool) : (pulse d j b).length = 2*d := by
  simp only [pulse,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

private def front (i : ℕ) := [true,false,false] ++ List.replicate i true

private def back (s i : ℕ) :=
  NatCode.encode (2*s-1-i) ++ [true,true,false] ++ NatCode.encode (2*s) ++ NatCode.encode s

private theorem picked_bits (s i : ℕ) :
    (picked s i).flatMap RawGate.encode = front i ++ false :: back s i := by
  simp [picked,front,back,RawGate.encode,RawGate.opBit,NatCode.encode,List.append_assoc]

private theorem plain_bits (s i : ℕ) (hs : 4 ≤ s) (hi : i < s) :
    (plain s).flatMap RawGate.encode = front i ++ true :: back s i := by
  have split (t : Bits) :
      List.replicate i true ++ true :: (List.replicate (2*s-1-i) true ++ t) =
        List.replicate (2*s) true ++ t := by
    rw [← List.cons_append,← List.replicate_succ,← List.append_assoc,← List.replicate_add,
      show i+(2*s-1-i+1) = 2*s by omega]
  have align (t : Bits) :
      true :: true :: true :: (List.replicate (2*s-3) true ++ t) =
        List.replicate (2*s) true ++ t := by
    change List.replicate (2*s-3+3) true ++ t = _
    rw [show 2*s-3+3 = 2*s by omega]
  simp [plain,front,back,RawGate.encode,RawGate.opBit,NatCode.encode,List.append_assoc,
    split,align]

theorem plain_width (s : ℕ) (hs : 4 ≤ s) :
    ((plain s).flatMap RawGate.encode).length = 5*s+9 := by
  simp [plain,RawGate.encode,NatCode.encode]
  omega

theorem picked_width (s i : ℕ) (hi : i < s) :
    ((picked s i).flatMap RawGate.encode).length = 5*s+9 := by
  simp [picked,RawGate.encode,NatCode.encode]
  omega

theorem pile_width (s j : ℕ) (hs : 4 ≤ s) :
    ((pile s j).flatMap RawGate.encode).length = (5*s+9)*j := by
  induction j with
  | zero => simp [pile]
  | succ j ih =>
    rw [pile,List.replicate_succ,List.flatten_cons,List.flatMap_append,List.length_append,
      plain_width s hs,Nat.mul_succ]
    exact (congrArg (fun n => 5*s+9+n) ih).trans (Nat.add_comm _ _)

private theorem pile_split (s d j : ℕ) (hj : j < d) :
    pile s d = pile s j ++ plain s ++ pile s (d-j-1) := by
  calc
    pile s d = pile s (j+1+(d-j-1)) := congrArg (pile s) (by omega)
    _ = _ := by
      rw [pile,List.replicate_add,List.flatten_append,List.replicate_succ',List.flatten_append]
      simp [pile]

private theorem flip_one (a b : Bits) :
    (a ++ false :: b).length = (a ++ true :: b).length ∧
    (a ++ false :: b)[a.length]? = some false ∧
    (a ++ true :: b)[a.length]? = some true ∧
    ∀ k, k ≠ a.length → (a ++ false :: b)[k]? = (a ++ true :: b)[k]? := by
  refine ⟨by simp,by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl,
    by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl,?_⟩
  intro k ne
  by_cases early : k < a.length
  · rw [List.getElem?_append_left early,List.getElem?_append_left early]
  rw [List.getElem?_append_right (le_of_not_gt early),List.getElem?_append_right (le_of_not_gt early),
    show k-a.length = (k-a.length-1)+1 by omega]
  rfl

theorem bits (C D : RawCircuit) (s d j i : ℕ) (hs : 4 ≤ s) (hj : j < d) (hi : i < s) :
    (C++blocks s d j i++D).encode.length = (C++pile s d++D).encode.length ∧
    (C++blocks s d j i++D).encode[place C D s d j i]? = some false ∧
    (C++pile s d++D).encode[place C D s d j i]? = some true ∧
    ∀ k : ℕ, k ≠ place C D s d j i →
      (C++blocks s d j i++D).encode[k]? = (C++pile s d++D).encode[k]? := by
  let a := NatCode.encode (C.length+2*d+D.length) ++ C.flatMap RawGate.encode ++
    (pile s j).flatMap RawGate.encode ++ front i
  let b := back s i ++ (pile s (d-j-1)).flatMap RawGate.encode ++ D.flatMap RawGate.encode
  have offset : place C D s d j i = a.length := by
    simp only [a,place,front,loc,List.length_append,pile_width s j hs,List.length_replicate,
      List.length_cons,List.length_nil]
    omega
  have on : (C++blocks s d j i++D).encode = a ++ false :: b := by
    rw [RawCircuit.encode,List.length_append,List.length_append,block_length s d j i hj]
    simp only [a,b,blocks,List.flatMap_append,picked_bits,List.append_assoc,List.cons_append]
  have off : (C++pile s d++D).encode = a ++ true :: b := by
    rw [RawCircuit.encode,List.length_append,List.length_append,pile_length,pile_split s d j hj]
    simp only [a,b,List.flatMap_append,plain_bits s i hs hi,List.append_assoc,List.cons_append]
  rw [offset,on,off]
  exact flip_one a b

theorem place_inj (C D : RawCircuit) (s d : ℕ) {j i j' i' : ℕ}
    (hi : i < s) (hi' : i' < s) (eq : place C D s d j i = place C D s d j' i') :
    j = j' ∧ i = i' := by
  have h := Nat.add_left_cancel eq
  unfold loc at h
  rcases lt_trichotomy j j' with lt|same|gt
  · have sep := Nat.mul_le_mul_left (5*s+9) (show j+1 ≤ j' from lt)
    rw [Nat.mul_succ] at sep
    omega
  · subst j'
    exact ⟨rfl,by omega⟩
  have sep := Nat.mul_le_mul_left (5*s+9) (show j'+1 ≤ j from gt)
  rw [Nat.mul_succ] at sep
  omega

variable {x : Bits} {s i j k d : ℕ} {b : Bool}

private theorem still (len : x.length = s) (big : 4 ≤ s) (d : ℕ) :
    Flat (data x s) (pile s d) (List.replicate (2*d) false) := by
  have two : 2 < x.length := by omega
  have second := (Needle.early len (show 2 < s by omega)).trans (List.getElem?_eq_getElem two)
  have step : Flat (data x s) (plain s) [false,false] :=
    .cons ⟨false,x[2],Needle.zero len,second,rfl⟩
      (.cons ⟨true,true,Needle.one len (i := 2*s-3) (by omega) (by omega),
        Needle.one len (i := s) le_rfl (by omega),rfl⟩ .nil)
  induction d with
  | zero => exact .nil
  | succ d ih =>
    rw [pile,List.replicate_succ,List.flatten_cons,show 2*(d+1)=2+2*d by omega,List.replicate_add]
    exact step.combine ih

private theorem active (len : x.length = s) (big : 4 ≤ s) (get : x[i]? = some b) :
    Flat (data x s) (picked s i) [b,true] := by
  have low := (List.getElem?_eq_some_iff.mp get).choose
  have left := (Needle.early len (show i < s by omega)).trans get
  have right := Needle.one len (i := 2*s-1-i) (by omega) (by omega)
  refine .cons ⟨b,true,left,right,?_⟩
    (.cons ⟨false,true,Needle.zero len,Needle.one len (i := s) le_rfl (by omega),rfl⟩ .nil)
  cases b <;> rfl

theorem quiet (d : ℕ) (len : x.length = s) (big : 4 ≤ s) :
    RawCircuit.evalAux? (pile s d) (data x s).toArray =
      some (data x s ++ List.replicate (2*d) false).toArray :=
  (still len big d).run

theorem deposit (d j : ℕ) (len : x.length = s) (big : 4 ≤ s) (get : x[i]? = some b) :
    RawCircuit.evalAux? (blocks s d j i) (data x s).toArray =
      some (data x s ++ pulse d j b).toArray :=
  (((still len big j).combine (active len big get)).combine (still len big (d-j-1))).run

theorem signals (hj : j < d) (hk : k < d) (b : Bool) :
    (pulse d j b)[2*k]? = some (if k=j then b else false) ∧
    (pulse d j b)[2*k+1]? = some (decide (k=j)) := by
  unfold pulse
  rcases lt_trichotomy k j with lt|rfl|gt
  · rw [ite_eq_right (ne_of_lt lt),decide_eq_false (ne_of_lt lt)]
    rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_left (by simp;omega),
      List.getElem?_append_left (by simp;omega),List.getElem?_append_left (by simp;omega)]
    simp [show 2*k<2*j by omega,show 2*k+1<2*j by omega]
  · rw [List.getElem?_append_left (by simp),List.getElem?_append_right (by simp),
      List.getElem?_append_left (by simp),List.getElem?_append_right (by simp)]
    simp
  rw [ite_eq_right (ne_of_gt gt),decide_eq_false (ne_of_gt gt)]
  rw [List.getElem?_append_right (by simp;omega),List.getElem?_append_right (by simp;omega)]
  simp [show 2*k-(2*j+2)<2*(d-j-1) by omega,show 2*k-(2*j+1)<2*(d-j-1) by omega]

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.bits
#print axioms CoastlineQ.Own.Bare.place_inj
#print axioms CoastlineQ.Own.Bare.quiet
#print axioms CoastlineQ.Own.Bare.deposit
#print axioms CoastlineQ.Own.Bare.signals
