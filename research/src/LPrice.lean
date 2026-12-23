import LBridge
import TProbe

/-! Use the original two oriented transition sums as exponents, in
their original directions. A path via a second puncture is a choice by
the prover. It is undone at closure. The missing K15 unit is taken out
of the first leg before transport across the chosen connector. -/
namespace KnotRoundTrip.Next.JointLink
open Complexity BarrierRoundTrip
open Stars (W)
open Thread (Public Built ports)
open Plain (sound price discarded)
open Turn (outgoing incoming)
open Register (Gate)
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {x y : W} {d : W → Bool}
def unit (x y : W) : ℤ := (∑ a∈ports x, Plain.weight y a : ℕ)
def route (X F : G) (x y : W) (d : W → Bool) :=
  X^(outgoing x d) * X^(-unit x y) * F * X^(incoming x y d) * F⁻¹
def travel (X Y : G) (r : ℕ) (x y : W) (d : W → Bool) :=
  route X (Artin.lock X Y r) x y d
def series (x y : W) (d : W → Bool) (r : ℕ) := chart (discarded x y d).card r
def span (x y : W) (d : W → Bool) (r : ℕ) := breadth (discarded x y d).card r

theorem charge (b : Built x y) : unit x y=1 := by rw [unit,Plain.unit b,Nat.cast_one]

theorem blank (b : Built x y) (X : G) (d : W → Bool) : route X 1 x y d=1 := by
  have l := Turn.telescope b d
  rw [route,charge b,inv_one,mul_one,mul_one,←zpow_add,←zpow_add,
    show outgoing x d + -(1:ℤ)+incoming x y d=0 by omega,zpow_zero]

theorem wired (b : Built x y) (s : sound x y d) (X F : G) :
    route X F x y d=Artin.tie (X^(discarded x y d).card) F := by
  obtain ⟨o,i,_⟩ := Turn.resolved b s
  rw [route,charge b,o,i,←zpow_add,show (1:ℤ)+((discarded x y d).card:ℤ)+ -1 =
    ((discarded x y d).card:ℤ) by omega,zpow_natCast,zpow_neg,zpow_natCast,Artin.tie]

theorem result (b : Built x y) (s : sound x y d) (r : ℕ) :
    (travel x0 y0 r x y d=1 ↔ price x y d=1) ∧
    (series x y d r=Polynomial.X+4 ↔ price x y d=1) ∧
    ((∀ (H : Type) [Group H] (X Y : H), travel X Y r x y d=1) ↔ price x y d=1) := by
  have p := Plain.amount b d
  have z : (discarded x y d).card=0 ↔ price x y d=1 := by omega
  have t : travel x0 y0 r x y d=Artin.loop x0 y0 (discarded x y d).card r := wired b s _ _
  have first : travel x0 y0 r x y d=1 ↔ price x y d=1 :=
    (by rw [t,(witness _ _).1,z])
  refine ⟨first,(clean _ _).trans z,⟨fun q => first.mp (q _ x0 y0),?_⟩⟩
  intro q H inst X Y
  rw [travel,wired b s,(z.mpr q),pow_zero,Artin.tie]
  simp

theorem three (b : Built x y) (s : sound x y d) (r : ℕ) :
    (travel x0 y0 r x y d≠1 ↔ 3≤price x y d) ∧
    (span x y d 0=2*price x y d) ∧
    ((series x y d r).eval (-4)=((discarded x y d).card:ℤ)^2*16^(2^r)) ∧
    (∃ f : Z, series x y d r-(Polynomial.X+4)=Polynomial.X^(r+2)*f ∧
      f.eval 0= -3*(-4:ℤ)^r*((discarded x y d).card:ℤ)^2) := by
  have h := Plain.amount b d
  refine ⟨?_,?_,minus _ _,initial _ _⟩
  · rw [Ne,(result b s r).1];omega
  rw [span,hinge,h]

theorem length (b : Built x y) (s : sound x y d) (a c : G)
    (rel : Artin.relation a c) (r : ℕ) (positive : 3≤price x y d) :
    ∃ k, (discarded x y d).card=k+1 ∧
      travel (a^2) (c^2) r x y d=(a^2)^r*Artin.run a c (Artin.picture (2*k+1) r)*((a^2)^r)⁻¹ ∧
      (Artin.picture (2*k+1) r).length=span x y d r ∧
      span x y d r=4*k+6*2^r := by
  have p := Plain.amount b d
  obtain ⟨k,t⟩ : ∃ k, (discarded x y d).card=k+1 := ⟨(discarded x y d).card-1,by omega⟩
  have l : travel (a^2) (c^2) r x y d=Artin.loop (a^2) (c^2) (discarded x y d).card r :=
    wired b s _ _
  rw [t] at l
  refine ⟨k,t,l.trans (Artin.normal rel r k),?_,?_⟩
  · rw [Artin.crossing,span,t,width]
  rw [span,t,width]

end
end KnotRoundTrip.Next.JointLink
