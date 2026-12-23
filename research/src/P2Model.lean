import P2Slots
import P2Many
import P2Wire
import P2Braid

/-! The two wiring conventions and the exact gate are all compared
on the same uniformly generated sequence of real formulas. This is
a new family, distinct from the old, four-address-bit fixture. -/
namespace KnotRoundTrip.Next.Reverse
open Complexity BarrierRoundTrip
open Stars (W)
open Thread (Public Built)
open Plain (sound price)
open Register (Gate)
open scoped Classical
noncomputable section
attribute [local irreducible] sample
variable {g c : W → W}

structure Counts (D : Gate) (x y : W) (n : ℕ) : Prop where
  left : (slots D x y true false).card=n+1
  right : (slots D x y true true).card=n
  weak : ∀ s, (slots D x y false s).card=n+1
  outside : ∀ i j, ((Thread.ports x).filter fun a => ∃ t, (a,t)∈slots D x y i j)=firstSet D x

theorem count_at {D : Gate} {x y z : W} (comp : Positive.compiled x y)
    (b : Built x z) (s : sound x z (D x)) {n : ℕ} (e : price x z (norm D x)=n) :
    Counts D x y n := by
  obtain ⟨l,r,t,_⟩ := totals comp b s
  rw [←e];exact ⟨l,r,t,same_outside comp D⟩

theorem complete_control (b : ∀ x, Built x (g x)) (c0 : ∀ x, Positive.compiled x (c x)) (z : W) :
    let x := sample z
    Counts nineGate x (c x) 19 ∧ Counts Carrier.base x (c x) 1 ∧
    (∃! h, missing nineGate x h) ∧ (∃! h, missing Carrier.base x h) ∧
    (∀ a, missing nineGate x a ↔ missing Carrier.base x a) ∧
    (∀ j, backward JointLink.x0 (JointLink.Artin.lock JointLink.x0 JointLink.y0 j) nineGate x ≠ 1) ∧
    (∀ (G : Type) [Group G] (X F : G), backward X F Carrier.base x=1) ∧
    (∀ a w, Positive.publicIO true x a w ↔ Positive.publicIO false x a w) := by
  let x := sample z
  have n := safe_nine (b x)
  have a := Carrier.safe_base (b x)
  have t := ten b z
  have l : price x (g x) (norm nineGate x)=19 := t.2.2.1
  have u : price x (g x) (norm Carrier.base x)=1 := by
    have low := (no_more (b x) Carrier.base).trans_eq t.2.2.2.2
    have q := Plain.amount (b x) (norm Carrier.base x)
    omega
  refine ⟨count_at (c0 x) (b x) n l,count_at (c0 x) (b x) a u,
    (second (b x) n).1,(second (b x) a).1,fun r =>
      (obligatory (b x) n).trans (obligatory (b x) a).symm,?_,?_,?_⟩
  · intro j
    apply (detect (b x) n j).1.mpr
    exact (amounts (b x) n).2.2.1.mp (by rw [l];decide)
  · intro G inst X F
    apply (cancel (b x) a X F).mpr
    rw [JointLink.wired (b x) (preserves (b x) a)]
    have p := Plain.amount (b x) (norm Carrier.base x)
    have e : (Plain.discarded x (g x) (norm Carrier.base x)).card=0 := by omega
    rw [e,pow_zero,JointLink.Artin.tie];group
  intro j w
  rw [Positive.fixed_IO,Positive.fixed_IO]

theorem model :
    Public nineGate ∧ Public Carrier.base ∧ sample∈FP ∧ Function.Injective sample ∧
    ∃ g∈FP, ∃ c∈FP, (∀ x, Built x (g x)) ∧ (∀ x, Positive.compiled x (c x)) ∧
      (∀ x, sound x (g x) (nineGate x) ∧ sound x (g x) (Carrier.base x)) ∧
      ∀ z, let x := sample z
        Counts nineGate x (c x) 19 ∧ Counts Carrier.base x (c x) 1 ∧
        price x (g x) (nineGate x)=19 ∧ price x (g x) (Carrier.base x)=1 ∧
        (∀ a, missing nineGate x a ↔ missing Carrier.base x a) := by
  obtain ⟨g,p,b⟩ := Thread.build
  obtain ⟨c,q,r⟩ := Positive.build
  refine ⟨public_nine,Carrier.public_base,sample_fp,sample_injective,
    g,p,c,q,b,r,fun x => ⟨safe_nine (b x),Carrier.safe_base (b x)⟩,fun z => ?_⟩
  have t := complete_control b r z
  have v := ten b z
  exact ⟨t.1,t.2.1,v.2.2.2.1,v.2.2.2.2,t.2.2.2.2.1⟩
end
end KnotRoundTrip.Next.Reverse
