import OwnCubePhysical
import OwnCubeAliases
import OwnCubeSpacing

/-! The two kinds of centers, all active rows and every chosen
minimal core are on the same real packet. The extra singleton
and the all-false control are separate paid codes. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Feedback.Native
open Port
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {E j k n K : ℕ} (A : TM j) (x : Qualified A) {y : W}

structure Page (A : TM j) (x : Qualified A) (b : Board E) (y : W) : Prop where
  actual : Origin A x b
  pivot : Middle b y
  qualified : b.page∉Shore.Q
  ample : Own.ample 1 0≤length A x
  repair : fits b.page (forcedSet b.page)
  proper : ∀ T, Core b.page T → forcedSet b.page ⊂ T

theorem pages (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x → ∀ E, K*(2^E+1)≤(length A x)^3 →
      ∃ (b : Board E) (y : W), Page A x b y := by
  obtain ⟨K,N,pos,make⟩ := pivot A active
  obtain ⟨_,H,_,cold⟩ := Bare.qualified A active
  refine ⟨K,max (max N H) (Own.ample 1 0),pos,fun x l E count => ?_⟩
  obtain ⟨a,big⟩ := max_le_iff.mp l
  obtain ⟨w,z⟩ := max_le_iff.mp a
  obtain ⟨b,o,c,y,only,len,sep⟩ := make x w E count
  have tag : Fault b.page b.base y := by
    refine ⟨c.short,len,fun v _ => ?_⟩
    unfold demand
    rw [Shore.applies,and_iff_right b.valid]
    exact only v
  have eq : b.page=Shore.page A x.val := o.1
  have negative := Shore.no x.property
  obtain ⟨_,X,_,_,_,_,_,_,table,off,_⟩ := cold x z
  refine ⟨b,y,o,⟨c,tag,sep⟩,fun yes => negative (eq ▸ yes),big,?_,?_⟩
  · rw [eq]
    exact ⟨_,cold_agrees A x.val negative table.formed.2 off⟩
  rw [eq]
  exact fun _ core => proper_core A x.val table.formed.2 off core

theorem more {J K n : ℕ} (p : 0<K) (big : 2*K≤J) :
    K*(2^(3*n)+1)≤(J*2^n)^3 := by
  have ok : 1≤2^(3*n) := Nat.two_pow_pos _
  apply le_trans _ (Port.scale (n:=n) (K:=2*K) (by omega) big)
  rw [Nat.mul_comm 2 K,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem ring_count {J : ℕ} (p : 0<J) (l : 100*J≤n) {b : Board (3*n)}
    (size : b.page.length=J*2^n) :
    2*Shore.width b.page*2^n<2^(3*n) := by
  rw [Crossing.dim b.valid,size,Coast.Native.trialBitLength]
  let r := 2^n
  have power : 100*J<r := l.trans_lt Nat.lt_two_pow_self
  have large : 1≤J*r := Nat.mul_pos p (Nat.two_pow_pos _)
  have step := Nat.mul_lt_mul_of_pos_right power (show 0<r from Nat.two_pow_pos _)
  rw [Nat.mul_assoc] at step
  rw [show 3*n=n*3 by ring,pow_mul,show (2^n)^3=r*r*r from by unfold r;ring]
  apply Nat.mul_lt_mul_of_pos_right _ (by exact Nat.two_pow_pos _)
  change 2*(2+5*(2*(J*r)+3)+2*(2*(J*r)+3+1)+2*(2+2))<r*r
  omega

def AllPages (A : TM j) (J : ℕ) :=
  ∀ n≥100*J, ∃ (x : Qualified A) (b : Board (3*n)) (y : W),
    b.page.length=J*2^n ∧ Page A x b y ∧ 2*Shore.width b.page*2^n<2^(3*n)

set_option maxHeartbeats 800000 in
theorem scale {U : ℕ → ℕ} {d : ℕ} (dec : A.DecidesInTime Shore.Q U) (speed : BigO U (·^d)) :
    ∃ J, 0<J ∧ AllPages A J := by
  obtain ⟨K,N,pos,provide⟩ := pages A (Cylinder.alive A dec)
  obtain ⟨H,get⟩ := Shore.cofinal dec speed
  obtain ⟨L,fill⟩ := Cylinder.each A H
  let J := max (2*K) (max N L)
  have high : 2*K≤J := le_max_left ..
  have active : 0<J := by omega
  refine ⟨J,active,fun n bound => ?_⟩
  let m := J*2^n
  have big : max N L≤m := (le_max_right ..).trans (Nat.le_mul_of_pos_right J (Nat.two_pow_pos _))
  obtain ⟨a,f⟩ := max_le_iff.mp big
  obtain ⟨oh,pull⟩ := fill m f
  obtain ⟨sub,card,_⟩ := Cylinder.fraction A m oh
  obtain ⟨z,mem⟩ := Finset.card_pos.mp (lt_of_lt_of_eq (Nat.two_pow_pos _) card.symm)
  have len := (Coast.Native.words_iff _ _).mp (sub mem)
  obtain ⟨pad,large,rfl⟩ := pull z mem
  let x : Qualified A := ⟨pad,(get pad large).1⟩
  have size : length A x=m := len
  obtain ⟨b,y,h⟩ := provide x (a.trans_eq size.symm) (3*n) (by rw [size];exact more pos high)
  have bsize : b.page.length=J*2^n := (congrArg List.length h.actual.1).trans size
  exact ⟨x,b,y,bsize,h,ring_count active bound bsize⟩

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.pages
#print axioms CoastlineQ.Own.Cube.scale
