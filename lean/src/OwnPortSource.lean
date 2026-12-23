import OwnPortBoard

/-! One ordinary decider and one counterexample algorithm precede
all scales, pages and probes. The packet length is a fixed multiple
of 2^n. Each complete original verification matrix has a selected
2^(3n)-square minor. -/
namespace CoastlineQ.Own.Port
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open PNP.Weaving (Supply)
open Needle (Bits)
open scoped Classical
noncomputable section

variable {j J K : ℕ} (A : TM j)

theorem scale {n : ℕ} (_p : 0<K) (big : K≤J) :
    K*2^(3*n)≤(J*2^n)^3 := by
  have a : K≤J^3 := big.trans (Nat.le_self_pow (by decide : (3:ℕ)≠0) J)
  rw [mul_pow,←pow_mul,Nat.mul_comm n 3]
  exact Nat.mul_le_mul_right _ a

def Panels (J : ℕ) :=
  ∀ n : ℕ, let N := J*2^n; 
    (Cylinder.block A N).card*2^Cylinder.overhead A=(2:ℕ)^N ∧
    ∀ p∈Cylinder.block A N, p.length=N ∧ p∉Shore.Q ∧
      ∃ (x : Qualified A) (b : Board (3*n)), b.page=p ∧ Origin A x b

set_option maxHeartbeats 750000 in
theorem panels (pos : 0<K) (dense : Needle.Dense A K) :
    ∃ J, 0<J ∧ Panels A J := by
  obtain ⟨H,d⟩ := dense
  let J := max K H
  have good : K≤J := le_max_left .. 
  refine ⟨J,pos.trans_le good,fun n => ?_⟩
  let N := J*2^n
  have wide : H≤N := (le_max_right K H).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  obtain ⟨size,all⟩ := d N wide
  refine ⟨size,fun p hit => ?_⟩
  obtain ⟨l,no,x,eq,w⟩ := all p hit
  have len : length A x=N := (congrArg List.length eq).trans l
  obtain ⟨b,a⟩ := choose A x (E:=3*n) w pos (by rw [len];exact scale pos good)
  exact ⟨l,no,x,b,a.1.trans eq,a⟩

set_option maxHeartbeats 750000 in
theorem board (n : ℕ) (all : Panels A J) :
    ∃ (x : Qualified A) (b : Board (3*n)),
      b.page∈Cylinder.block A (J*2^n) ∧ b.page.length=J*2^n ∧ b.page∉Shore.Q ∧ Origin A x b := by
  obtain ⟨mass,get⟩ := all n
  have pos : 0<(Cylinder.block A (J*2^n)).card := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,zero_mul] at mass
    exact (Nat.two_pow_pos _).ne mass
  obtain ⟨p,l⟩ := Finset.card_pos.mp pos
  obtain ⟨size,no,x,b,eq,yes⟩ := get p l
  exact ⟨x,b,eq.symm ▸ l,(congrArg List.length eq).trans size,fun f => no (eq ▸ f),yes⟩

structure Global (A : TM j) (F : Bits → Bits) (J : ℕ) : Prop where
  active : 0<J
  decides : fast A
  search : F∈FP
  honest : Coast.uniformRow Shore.dom Shore.body Shore.width F
  pages : Panels A J

theorem source (s : Supply) :
    ∃ (j : ℕ) (A : TM j) (F : Bits → Bits) (J : ℕ), Global A F J := by
  obtain ⟨k,D,T,a,K,F,dec,speed,pos,h,fp,uniform⟩ := Needle.collapse (Source.supply ⟨s⟩)
  obtain ⟨d,p,ok⟩ := panels D pos h
  exact ⟨k,D,F,d,p,⟨a,T,dec,speed⟩,fp,uniform,ok⟩

end
end CoastlineQ.Own.Port
#print axioms CoastlineQ.Own.Port.source
#print axioms CoastlineQ.Own.Port.board
