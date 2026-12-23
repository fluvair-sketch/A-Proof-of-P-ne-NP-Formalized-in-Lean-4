import VLLoopTensor
import VLTripleCore

/-! The whole loop has four-factor width 19+k. Its signed change
has width k, although only two addresses change their individual
three-way width. Both formulas allow mixed terms and height charges. -/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open Source (Word)
open Zeta (Rect Obs)
open Batch (Four Charged)
variable {x : Word} {q : ℕ}

abbrev Size (x : Word) := Carrier ⊕ Positive x
def L0 : Carrier := .inr ((),false)
def L1 : Carrier := .inr ((),true)
def rp : Size x → Carrier
  | .inl i => i
  | .inr _ => L0
def cp : Size x → Carrier
  | .inl i => i
  | .inr _ => L1
def rs : Size x → Obs Word
  | .inl _ => Obs.point (root x)
  | .inr i => (Obs.point i.val).diff (Obs.point (perm x i.val))
def cs : Size x → Obs (Choice Word)
  | .inl _ => Obs.point (.inl false)
  | .inr i => (Obs.point (.inr i.val)).diff (Obs.point (.inl false))
def J (x : Word) : Rect Carrier Word (Choice Word) (Size x) := ⟨rp,cp,rs,cs⟩
def K (x : Word) : Rect Carrier Word (Choice Word) (Positive x) :=
  ⟨fun _ => L0,fun _ => L1,fun i => Obs.point i.val,fun i => Obs.point (.inr i.val)⟩

theorem size (x : Word) : Fintype.card (Size x) = 19+count x := by
  unfold Size count
  rw [Fintype.card_sum,size19,Fintype.card_coe]

theorem yes (i : Positive x) : live x i.val := real_mem.mp i.property

theorem at_gate (a w : Word) :
    simpleT x (a,.inr w) L0 L1 = indicator (Prow x a w) :=
  Triple.exposed (Prow x a) w

theorem at_change (x a w : Word) :
    changeT x (a,.inr w) L0 L1 =
      if live x w then (if a=w then 1 else 0) - (if a=root x then 1 else 0) else 0 := by
  have h : hardT x (a,.inr w) L0 L1 = indicator (H x a w) := Triple.exposed (H x a) w
  rw [changeT,Pi.sub_apply,Matrix.sub_apply,at_gate,h,delta]

theorem delta_on_keys (i j : Positive x) :
    changeT x (i.val,.inr j.val) L0 L1 = if i=j then 1 else 0 := by
  rw [at_change,ite_eq_left (yes j),ite_eq_right (yes i).2,sub_zero]
  by_cases e : i=j
  · simp [e]
  · simp [e,show i.val ≠ j.val from fun eq => e (Subtype.ext eq)]

theorem change_id (x : Word) : (K x).read (changeT x) = 1 := by
  ext i j
  rw [Rect.score,Matrix.one_apply]
  exact delta_on_keys i j

theorem unit (x a : Word) : simpleT x (a,.inl false) = 1 := rfl
theorem idle (x w : Word) : simpleT x (root x,.inr w) = 1 := by
  simp [simpleT,tensor,P_base]

theorem full_id (x : Word) : (J x).read (simpleT x) = 1 := by
  ext i j
  rw [Rect.score,Matrix.one_apply]
  rcases i with i|i <;> rcases j with j|j
  · simp only [J,rp,cp,rs,cs,Obs.at_point,unit,Matrix.one_apply,Sum.inl.injEq]
  · simp [J,rp,cp,rs,cs,Obs.at_diff,Obs.at_point,unit,idle]
  · simp [J,rp,cp,rs,cs,Obs.at_diff,Obs.at_point,unit]
  · simp only [J,rp,cp,rs,cs,Obs.at_diff,Obs.at_point,unit,sub_self,sub_zero,Sum.inr.injEq]
    have h := delta_on_keys i j
    rw [changeT,Pi.sub_apply,Matrix.sub_apply,hardT,row] at h
    exact h

theorem safe (bound : 8*(19+count x) ≤ 2^q) : (J x).Safe q ∧ (K x).Safe q := by
  constructor
  · intro i j
    rw [size]
    have le (t : Size x) : (cs t).mass ≤ 2 := by cases t <;> simp [cs,Obs.diff,Obs.point]
    have lt (t : Size x) : (rs t).mass ≤ 2 := by cases t <;> simp [rs,Obs.diff,Obs.point]
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le _)) (lt _)).trans ?_
    omega
  · intro i j
    simp only [K,Positive,Fintype.card_coe,Obs.point]
    unfold count at bound
    omega

def totalPrice (T : Panel) (q : ℕ) := {p | ∃ a b, Charged T q a b ∧ p=a+b}

theorem joint_prices (bound : 8*(19+count x) ≤ 2^q) :
    IsLeast (totalPrice (simpleT x) q) (q*(19+count x)) ∧
    IsLeast (totalPrice (hardT x) q) (q*(19+count x)) ∧
    IsLeast (totalPrice (changeT x) q) (q*count x) := by
  obtain ⟨_,_,a,b⟩ := upper x q
  have one : IsLeast (totalPrice (simpleT x) q) (q*(19+count x)) := by
    refine ⟨⟨_,_,a,by rw [Nat.mul_add]⟩,?_⟩
    rintro _ ⟨_,_,bill,rfl⟩
    simpa only [size] using (J x).cost (full_id x) (safe bound).1 bill
  have eq : totalPrice (hardT x) q = totalPrice (simpleT x) q := by
    ext k
    simp only [totalPrice,Set.mem_ofPred_eq,(identical x).2]
  refine ⟨one,eq.symm ▸ one,⟨_,_,b,(Nat.zero_add _).symm⟩,?_⟩
  rintro _ ⟨_,_,bill,rfl⟩
  simpa only [Positive,Fintype.card_coe,count] using (K x).cost (change_id x) (safe bound).2 bill

theorem ranks (x : Word) :
    IsLeast {k | Four (simpleT x) k} (19+count x) ∧
    IsLeast {k | Four (hardT x) k} (19+count x) ∧
    IsLeast {k | Four (changeT x) k} (count x) := by
  obtain ⟨a,b,_⟩ := upper x 0
  have le : ∀ k, Four (simpleT x) k → 19+count x ≤ k := fun _ h =>
    (size x).symm.trans_le ((J x).floor (full_id x) h)
  refine ⟨⟨a,fun k h => le k h⟩,⟨((identical x).1 _).mpr a,fun k h => le k
    (((identical x).1 k).mp h)⟩,b,fun _ h => ?_⟩
  simpa only [Positive,Fintype.card_coe,count] using (K x).floor (change_id x) h

end
end VerifierLift.Loop
