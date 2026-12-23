import OwnAdmission
import OwnWidePrice

/-! The time label is external and is written after fixing the
machine and the length. More than half the bits can still be chosen
arbitrarily. Both labels expand to words of the original width. -/
namespace CoastlineQ.Own.Contest
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Cylinder
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (T : ℕ → ℕ)

def elapsed (n : ℕ) := Finish.duration j n (n-(2*(desc A).length+2)) (T n)
def spare (n : ℕ) := n-(overhead A+Tag.cost A (elapsed A T n))
def inputAt (n : ℕ) (y : Bits) := Cylinder.code A (Tag.payload A (elapsed A T n) y)

theorem injective (n : ℕ) : Function.Injective (inputAt A T n) := by
  intro a b e
  have k := Cylinder.injective A e
  simpa only [Tag.payload,Tag.write,pair,List.append_cancel_left_eq] using k

theorem append (t : ℕ) (y z : Bits) :
    Tag.payload A t (y++z)=Tag.payload A t y++z := by
  simp only [Tag.payload,Tag.write,pair,List.append_assoc]

theorem cost (v : ℕ) : Tag.cost A v≤4*v.size+Tag.cost A 0 := by
  have l := Nat.size_le_size (Nat.sub_le v 5)
  simp only [Tag.cost,Tag.fee,Tag.finish,Tag.start,Nat.zero_sub,Nat.size_zero]
  omega

theorem reserve (gentle : Growth.modest T) (H : ℕ) :
    ∃ N, ∀ n≥N, n/2≤spare A T n ∧ (H+(desc A).length).size≤spare A T n ∧
      overhead A+Tag.cost A (elapsed A T n)≤n ∧ (elapsed A T n).size≤n := by
  obtain ⟨m,h⟩ := Growth.stamp j gentle
  let z := (H+(desc A).length).size
  refine ⟨max m (4*(overhead A+Tag.cost A 0+z+1)),fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  have time : (elapsed A T n).size≤n/16 := h n a _ (Nat.sub_le ..)
  have fee := cost A (elapsed A T n)
  unfold spare
  unfold z at b
  omega

theorem total (d : ℕ) :
    (Shore.page A d).length=2*(desc A).length+2+(Shore.total A d).length :=
  pair_length .. 

theorem elapsed_eq {n d : ℕ} (h : (Shore.page A d).length=n) :
    last A d (T (Shore.page A d).length)=elapsed A T n := by
  have u := total A d
  have v : n-(2*(desc A).length+2)=(Shore.total A d).length := by omega
  rw [last,elapsed,h,v]

theorem deadline (d : ℕ) :
    (Select.packet A d).d=2^(2*(Shore.page A d).length+2) :=
  congrArg (fun n => (2:ℕ)^n) (Coast.Native.original_width (total:=Shore.total A d) _
    (Coast.Native.room (machine A))).2.1

theorem printed {n d : ℕ} {y : Bits}
    (word : Shore.page A d=inputAt A T n y) (len : (Shore.page A d).length=n)
    (room : overhead A+Tag.cost A (elapsed A T n)≤n) (small : (elapsed A T n).size≤n) :
    Printed A d (T (Shore.page A d).length) := by
  let t := elapsed A T n
  have size : Tag.cost A t≤n := (Nat.le_add_left _ _).trans room
  have eq : Shore.page A d=pair (desc A) (Tag.payload A t (y++[true])) := by
    rw [word,inputAt,append]
    rfl
  have c := Tag.labels A t (y++[true]) n size (congrArg List.length eq.symm |>.trans len)
  have w : Shore.span A d=2*n+3 := by rw [Shore.time_level,len]
  have e := elapsed_eq A T len
  constructor
  · rw [e,deadline,len]
    exact (Nat.size_le.mp small).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [e,w]
    exact Tag.fit A (size.trans (by omega))
  · rw [e,w,eq];exact c.1
  · rw [e,w,eq];exact c.2

theorem free (gentle : Growth.modest T) (H : ℕ) :
    ∃ N, ∀ n≥N, n/2≤spare A T n ∧
      ∀ y : Bits, y.length=spare A T n →
        (inputAt A T n y).length=n ∧
        ∃ d≥H, Shore.page A d=inputAt A T n y ∧ Printed A d (T (Shore.page A d).length) := by
  obtain ⟨N,g⟩ := reserve A T gentle H
  refine ⟨N,fun n l => ?_⟩
  obtain ⟨high,cap,size,time⟩ := g n l
  refine ⟨high,fun y h => ?_⟩
  have len : (inputAt A T n y).length=n := by
    rw [inputAt,Cylinder.size,Tag.size_payload,h,spare]
    omega
  have k : (H+(desc A).length).size≤(Tag.payload A (elapsed A T n) y).length := by
    rw [Tag.size_payload,h]
    exact cap.trans (Nat.le_add_left _ _)
  obtain ⟨d,v,r⟩ := Cylinder.page A H _ k
  have eq : Shore.page A d=inputAt A T n y := r
  exact ⟨len,d,v,eq,printed A T eq ((congrArg List.length eq).trans len) size time⟩
end
end CoastlineQ.Own.Contest
#print axioms CoastlineQ.Own.Contest.reserve
#print axioms CoastlineQ.Own.Contest.printed
#print axioms CoastlineQ.Own.Contest.free
