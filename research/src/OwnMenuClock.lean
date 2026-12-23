import OwnRealAuthor
import OwnMenuWord
import OwnExponential

/-! A singleton state label and the exact physical time of the old
pair, still inside the original tagged packet. No qualification is
used to choose this time or the state. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open scoped Classical
noncomputable section

def pin (i : ℕ) : Bits := List.replicate i false ++ [true]

theorem pinned (i k : ℕ) : (pin i)[k]?.getD false=true ↔ k=i := by
  rcases lt_trichotomy k i with h|h|h
  · rw [pin,List.getElem?_append_left (by simpa using h)]
    simp [h,ne_of_lt h]
  · subst k
    rw [pin,List.getElem?_append_right (by simp)]
    simp
  have l : (pin i).length≤k := by simp [pin]; omega
  rw [List.getElem?_eq_none l]
  simp [ne_of_gt h]

theorem gap (j n b t : ℕ) (pos : 0<t) :
    RealAuthor.stamp j n b t+(10+6*(j+1)*t)=Finish.duration j n b t := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.succ_eq_add_one,RealAuthor.formula,Finish.duration]
  ring

variable {j : ℕ} (A : TM j) (T : ℕ → ℕ)

def moment (n : ℕ) := Contest.elapsed A T n-(10+6*(j+1)*T n)

theorem stamp_eq {n d : ℕ} (len : (Shore.page A d).length=n) (pos : 0<T n) :
    RealAuthor.whenAt A d (T (Shore.page A d).length)=moment A T n := by
  have e := Contest.elapsed_eq A T len
  unfold Contest.last at e
  have h := gap j (Shore.page A d).length (Shore.total A d).length
    (T (Shore.page A d).length) (len.symm ▸ pos)
  rw [e,len] at h
  unfold RealAuthor.whenAt moment
  rw [len,← h,Nat.add_sub_cancel]

def suffixBits (n : ℕ) (mask y : Bits) :=
  pair (Tag.pack (moment A T n)) (pair mask y)

def extraCost (n : ℕ) (mask : Bits) :=
  2*(moment A T n).size+2+2*mask.length+2

theorem suffix_size (n : ℕ) (mask y : Bits) :
    (suffixBits A T n mask y).length=extraCost A T n mask+y.length := by
  rw [suffixBits,pair_length,pair_length,Tag.pack,Nat.length_toBits,extraCost]
  omega

def spare (mask : Bits) (n : ℕ) := Contest.spare A T n-extraCost A T n mask
def inputAt (mask : Bits) (n : ℕ) (y : Bits) :=
  Contest.inputAt A T n (suffixBits A T n mask y)

theorem injective (mask : Bits) (n : ℕ) : Function.Injective (inputAt A T mask n) := by
  intro y z eq
  have e := Contest.injective A T n eq
  simpa only [suffixBits,pair,List.append_cancel_left_eq] using e

theorem reserve (gentle : Growth.modest T) (mask : Bits) :
    ∃ N, ∀ n≥N, n/2≤spare A T mask n ∧ extraCost A T n mask≤Contest.spare A T n := by
  obtain ⟨m,h⟩ := Growth.stamp j gentle
  refine ⟨max m (8*(Cylinder.overhead A+Tag.cost A 0+2*mask.length+5)),fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  have time : (Contest.elapsed A T n).size≤n/16 := h n a _ (Nat.sub_le ..)
  have early := Nat.size_le_size (show moment A T n≤Contest.elapsed A T n from Nat.sub_le ..)
  have cost := Contest.cost A (Contest.elapsed A T n)
  unfold spare Contest.spare extraCost
  omega

theorem word {d n : ℕ} {mask y : Bits} (eq : Shore.page A d=inputAt A T mask n y) :
    Shore.page A d=pair (Cylinder.desc A)
      (payload A (Contest.elapsed A T n) (moment A T n) mask (y++[true])) := by
  rw [eq,inputAt,Contest.inputAt,payload]
  rw [show pair (Tag.pack (moment A T n)) (pair mask (y++[true]))=
    suffixBits A T n mask y ++ [true] by simp only [suffixBits,pair,List.append_assoc]]
  rw [Contest.append]
  rfl

theorem free (gentle : Growth.modest T) (H : ℕ) (mask : Bits) :
    ∃ N, ∀ n≥N, n/2≤spare A T mask n ∧
      (moment A T n).size≤n ∧ Tag.cost A (Contest.elapsed A T n)≤n ∧
      ∀ y : Bits, y.length=spare A T mask n →
        (inputAt A T mask n y).length=n ∧
        ∃ d≥H, Shore.page A d=inputAt A T mask n y ∧
          Contest.Printed A d (T (Shore.page A d).length) := by
  obtain ⟨N,use⟩ := Contest.free A T gentle H
  obtain ⟨M,pay⟩ := reserve A T gentle mask
  obtain ⟨L,cost⟩ := Contest.reserve A T gentle H
  refine ⟨max N (max M L),fun n big => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp big
  obtain ⟨c,d⟩ := max_le_iff.mp b
  obtain ⟨half,room⟩ := pay n c
  obtain ⟨_,_,tag,time⟩ := cost n d
  refine ⟨half,(Nat.size_le_size (Nat.sub_le ..)).trans time,(Nat.le_add_left ..).trans tag,
    fun y width => (use n a).2 (suffixBits A T n mask y) ?_⟩
  rw [suffix_size,width,spare,Nat.add_sub_of_le room]

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.gap
#print axioms CoastlineQ.Own.Menu.free
#print axioms CoastlineQ.Own.Menu.stamp_eq
