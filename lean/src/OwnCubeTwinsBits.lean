import OwnCubeTwinsTruth

/-! Physical bit indices and numerical paddings. At the center the
total padded length is exactly 2^m. Increasing the padding by 2^i
for i<m therefore toggles just free little-endian bit i. -/
namespace CoastlineQ.Own.Cube.Twins
open Complexity Complexity.TM
open KnotRoundTrip.Next
open Coast.Native (Bits)
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section

def zero (m : ℕ) := List.replicate m false
def unit (m i : ℕ) := zero i ++ true::zero (m-i-1)

theorem even (m : ℕ) : parity (zero m)=false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show zero (m+1)=false::zero m from List.replicate_succ,parity,ih]
    rfl

theorem odd (m i : ℕ) : parity (unit m i)=true := by
  rw [unit,append,even,parity,even]
  rfl

theorem unit_length {m i : ℕ} (le : i<m) : (unit m i).length=m := by
  simp only [unit,zero,List.length_append,List.length_cons,List.length_replicate]
  omega

theorem shift_bits (m v : ℕ) (nz : v≠0) : (2^m*v).bits=zero m++v.bits := by
  induction m with
  | zero => simp [zero]
  | succ m ih =>
    have pos : 2^m*v≠0 := Nat.mul_ne_zero (Nat.two_pow_pos _).ne' nz
    rw [pow_succ',Nat.mul_assoc,Nat.bit0_bits _ pos,ih]
    rw [show zero (m+1)=false::zero m from List.replicate_succ]
    rfl

theorem center_bits (m : ℕ) : (2^m).bits=zero m++[true] := by
  simpa only [Nat.mul_one,Nat.one_bits] using shift_bits m 1 (by decide)

theorem neighbor_bits {m i : ℕ} (le : i<m) : (2^m+2^i).bits=unit m i++[true] := by
  have eq : 2^m+2^i=2^i*(2*2^(m-i-1)+1) := by
    rw [Nat.mul_add,Nat.mul_one,←pow_succ',←pow_add,show i+(m-i-1+1)=m by omega]
  rw [eq,shift_bits _ _ (Nat.succ_ne_zero _),Nat.bit1_bits,center_bits,unit,List.append_assoc]
  rfl

theorem bit_pair (pre suffix : Bits) :
    Needle.Flip (pre++false::suffix) (pre++true::suffix) pre.length := by
  refine ⟨by simp,?_,?_,?_⟩
  · rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  · rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  intro i ne
  by_cases low : i<pre.length
  · rw [List.getElem?_append_left low,List.getElem?_append_left low]
  rw [List.getElem?_append_right (le_of_not_gt low),List.getElem?_append_right (le_of_not_gt low)]
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i-pre.length≠0)
  rw [h]
  rfl

theorem zero_split {m i : ℕ} (le : i<m) :
    zero m=zero i++false::zero (m-i-1) := by
  have h : zero (i+(m-i-1+1))=zero i++false::zero (m-i-1) := by
    unfold zero
    rw [List.replicate_add,List.replicate_succ]
  rwa [show i+(m-i-1+1)=m by omega] at h

variable {j : ℕ} (A : TM j)

def basePad (m : ℕ) := 2^m-(Cylinder.desc A).length
def location (i : ℕ) := 2*(Cylinder.desc A).length+2+i

theorem free_flip (u v : Bits) :
    Needle.Flip (Cylinder.code A (u++false::v)) (Cylinder.code A (u++true::v))
      (location A u.length) := by
  have result := bit_pair (delimit (Cylinder.desc A)++u) (v++[true])
  simpa only [Cylinder.code,location,pair,List.length_append,delimit_length,
    List.append_assoc,List.cons_append] using result

theorem free_at {m i : ℕ} (le : i<m) :
    Needle.Flip (Cylinder.code A (zero m)) (Cylinder.code A (unit m i)) (location A i) := by
  rw [zero_split le,unit]
  simpa only [zero,List.length_replicate] using free_flip A (zero i) (zero (m-i-1))

theorem length_at {m : ℕ} (large : (Cylinder.desc A).length≤2^m) (s : ℕ) :
    (selfPadded (nativePackedCompilerTM A) (basePad A m+s)).length=2^m+s := by
  rw [selfPadded,List.length_append,List.length_replicate]
  change (Cylinder.desc A).length+(2^m-(Cylinder.desc A).length+s)=_
  omega

theorem base_page {m : ℕ} (large : (Cylinder.desc A).length≤2^m) :
    Shore.page A (basePad A m)=Cylinder.code A (zero m) := by
  have len := length_at A large 0
  simp only [Nat.add_zero] at len
  rw [Shore.page,selfPacket,len,center_bits]
  rfl

theorem neighbor_page {m i : ℕ} (large : (Cylinder.desc A).length≤2^m) (le : i<m) :
    Shore.page A (basePad A m+2^i)=Cylinder.code A (unit m i) := by
  rw [Shore.page,selfPacket,length_at A large,neighbor_bits le]
  rfl

end
end CoastlineQ.Own.Cube.Twins
#print axioms CoastlineQ.Own.Cube.Twins.neighbor_bits
#print axioms CoastlineQ.Own.Cube.Twins.free_at
#print axioms CoastlineQ.Own.Cube.Twins.neighbor_page
