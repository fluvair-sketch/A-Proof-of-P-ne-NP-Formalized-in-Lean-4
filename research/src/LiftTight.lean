import LiftBoth
import P2Model

/-! The same input, same optimum, and the same positive packet account
for the missing tag on the right and for a trivial corrected braid.
The unique unit is visible even at cost one. -/
namespace KnotRoundTrip.Next.LiftAnswers
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Thread (best Built Public)
open Reverse (backward missing packet count)
open scoped Classical
noncomputable section

def fixed (z : W) := Center.atCenter gate z

theorem charge {x y : W} (b : Built x y) {D : Register.Gate}
    (s : Plain.sound x y (D x)) (e : Plain.price x y (D x)=1) :
    Plain.price x y (Reverse.norm D x)=1 ∧
    (Reverse.lastSet D x).card=0 ∧
    (Reverse.firstSet D x).card=1 ∧
    count D x false=2 ∧ count D x true=1 ∧
    (∀ (G : Type) [Group G] (X F : G), backward X F D x=1) := by
  obtain ⟨t,_,a,l⟩ := Reverse.original b s
  obtain ⟨u,v,_⟩ := Reverse.amounts b s
  have q : (Reverse.lastSet D x).card=0 := by omega
  refine ⟨by omega,q,by omega,by omega,by omega,?_⟩
  intro G inst X F
  rw [Reverse.factor b s,q,pow_zero,JointLink.Artin.tie];group

def oneMark (z x h : W) :=
  (∀ a, missing (fixed z) x a ↔ a=h) ∧
  (∃! w, packet (fixed z) x h w) ∧
  (∀ w, packet (fixed z) x h w →
    Positive.exhaustive x h w ∧ Positive.listed h w false true ∧
    Positive.listed h w true false ∧ ¬Positive.listed h w true true ∧
    Positive.sent h w false=2 ∧ Positive.sent h w true=1) ∧
  count (fixed z) x false=2 ∧ count (fixed z) x true=1 ∧
  ∀ (G : Type) [Group G] (X F : G), backward X F (fixed z) x=1

theorem mark {g : W → W} (b : ∀ x, Built x (g x)) (z : W) (s : Bool) {h : W}
    (m : best (arm z s) h) :
    let x := arm z s
    Shores.hole (g x) h ∧ Plain.price x (g x) (gate z)=1 ∧ oneMark z x h := by
  let x := arm z s
  have u := optimal b z s
  have safe : Plain.sound x (g x) (fixed z x) := u.1
  have f (a : W) : missing (fixed z) x a ↔ a=h :=
    (Reverse.obligatory (b x) safe).trans
      ⟨fun t => (Thread.max_unique _).unique t m,fun e => e.symm ▸ m⟩
  obtain ⟨a,c⟩ := (Reverse.second (b x) safe).2 h ((f h).mpr rfl)
  obtain ⟨_,_,_,rest⟩ := charge (b x) safe u.2
  exact ⟨(Thread.missing (b x) h).mpr m,u.2,f,a,c,rest⟩

theorem second_leg :
    solve∈FP ∧ respond∈FP ∧ Public gate ∧
    ∃ g∈FP, ∃ c∈FP, (∀ x, Built x (g x)) ∧ (∀ x, Positive.compiled x (c x)) ∧
    ∀ z, let x := rightBoard z
         Plain.sound x (g x) (gate z) ∧
         Shores.hole (g x) (solve z) ∧ Plain.price x (g x) (gate z)=1 ∧
         oneMark z x (solve z) ∧ Reverse.Counts (fixed z) x (c x) 1 ∧
         (Shores.side (solve z)=true ↔ asks z) := by
  obtain ⟨g,p,b⟩ := Thread.build
  obtain ⟨c,q,r⟩ := Positive.build
  refine ⟨solve_fp,response_fp,public_gate,g,p,c,q,b,r,fun z => ?_⟩
  let x := rightBoard z
  obtain ⟨h,e,f⟩ := mark b z true (selected z)
  have s : Plain.sound x (g x) (fixed z x) := (optimal b z true).1
  exact ⟨s,h,e,f,Reverse.count_at (r x) (b x) s (charge (b x) s e).1,
    (Thread.answer (selected z)).1.trans (answer z)⟩

end
end KnotRoundTrip.Next.LiftAnswers
