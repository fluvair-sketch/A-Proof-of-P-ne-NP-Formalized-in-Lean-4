import Mathlib.Tactic.Group
import PNP.TriangleSimulation
import Mathlib.Logic.Equiv.Defs
import Mathlib.GroupTheory.Perm.Basic

/-!
Fixed-terminal transfer for medial racks, including disconnected racks.
It is not asserted that raw points in two different orbits have matching
stabilizers. Only the rightmost leaf must agree across the two rows.
-/
namespace KnotRoundTrip.Next
open Equiv
noncomputable section

structure Rack {A : Type} (f : A → A → A) : Prop where
  bij : ∀ x, Function.Bijective (f x)
  sd : ∀ i j k, f i (f j k)=f (f i j) (f i k)
  medial : ∀ i j k l, f (f i j) (f k l)=f (f i k) (f j l)

namespace Rack
variable {A : Type} {f : A → A → A} (r : Rack f)
def tr (x : A) : Perm A := Equiv.ofBijective (f x) (r.bij x)

theorem dist (a b : A) : r.tr (f a b) = r.tr a * r.tr b * (r.tr a)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  ext k
  exact (r.sd a b k).symm

theorem switch (a b c : A) : r.tr (f a b) * r.tr c = r.tr (f a c) * r.tr b := by
  ext k
  exact r.medial a b c k

def Good (g : Perm A) := ∀ a b, r.tr a * g * (r.tr a)⁻¹=r.tr b * g * (r.tr b)⁻¹

theorem one : r.Good 1 := by intro a b;group

theorem difference (x y : A) : r.Good (r.tr x * (r.tr y)⁻¹) := by
  intro a b
  obtain ⟨c,rfl⟩ := (r.bij a).surjective b
  have q (s : A) : r.tr (f a s)=r.tr (f a c)*r.tr s*(r.tr c)⁻¹ :=
    (eq_mul_inv_iff_mul_eq).mpr (r.switch a s c)
  calc
    _ = r.tr (f a x)*(r.tr (f a y))⁻¹ := by rw [r.dist,r.dist];group
    _ = _ := by rw [q x,q y];group

theorem back {g : Perm A} (h : r.Good g) (a b : A) :
    (r.tr a)⁻¹*g*r.tr a=(r.tr b)⁻¹*g*r.tr b := by
  have e := h b (f b a)
  rw [r.dist] at e
  have t := congrArg (fun z => (r.tr a)⁻¹*(r.tr b)⁻¹*z*r.tr b*r.tr a) e
  group at t
  exact t

theorem forward {g : Perm A} (h : r.Good g) (a : A) :
    r.Good (r.tr a*g*(r.tr a)⁻¹) := by
  intro x y
  obtain ⟨u,rfl⟩ := (r.bij a).surjective x
  obtain ⟨v,rfl⟩ := (r.bij a).surjective y
  rw [r.dist,r.dist]
  calc
    _ = r.tr a * (r.tr u*g*(r.tr u)⁻¹) * (r.tr a)⁻¹ := by group
    _ = _ := by rw [h u v];group

theorem backward {g : Perm A} (h : r.Good g) (a : A) :
    r.Good ((r.tr a)⁻¹*g*r.tr a) := by
  intro x y
  have e := h (f a x) (f a y)
  rw [r.dist,r.dist] at e
  have t := congrArg (fun z => (r.tr a)⁻¹*z*r.tr a) e
  group at t
  group
  exact t

theorem times {g k : Perm A} (h : r.Good g) (j : r.Good k) : r.Good (g*k) := by
  intro a b
  calc
    _ = (r.tr a*g*(r.tr a)⁻¹)*(r.tr a*k*(r.tr a)⁻¹) := by group
    _ = _ := by rw [h a b,j a b];group

theorem move {g : Perm A} (h : r.Good g) (a b : A) :
    r.Good ((r.tr a)⁻¹*g*r.tr b) := by
  obtain ⟨u,rfl⟩ := (r.bij a).surjective b
  have t := r.times (r.backward h a) (r.difference u a)
  rw [r.dist]
  convert t using 1
  group

def box (a b c d : A) :=
  ∀ g : Perm A, r.Good g →
    (r.tr a)⁻¹*g*r.tr b=(r.tr c)⁻¹*g*r.tr d ∧
    r.tr a*g*(r.tr b)⁻¹=r.tr c*g*(r.tr d)⁻¹

def edge (a b c d : A) :=
  ∀ g : Perm A, r.Good g → (a=g b ↔ c=g d)

theorem horizontal (a b : A) : r.box a a b b := fun _ h => ⟨r.back h a b,h _ _⟩
theorem vertical (a b : A) : r.box a b a b ∧ r.edge a b a b :=
  ⟨fun _ _ => ⟨rfl,rfl⟩, fun _ _ => Iff.rfl⟩

variable {a b c d e i j k : A}

theorem push (x : r.box a b c d) (y : r.box e i j k) :
    r.box (f a e) (f b i) (f c j) (f d k) := by
  intro g h
  let u := (r.tr a)⁻¹*g*r.tr b
  have hu : r.Good u := r.move h _ _
  have hy := (y u hu).1
  have hy' := (y u hu).2
  have hg := (x g h).1
  have m := (x _ (r.move hu e i)).2
  have v : r.Good (r.tr e*u*(r.tr i)⁻¹) := by
    have t := r.times (r.forward hu e) (r.difference e i)
    convert t using 1
    group
  have m' := (x _ v).2
  rw [r.dist,r.dist,r.dist,r.dist]
  constructor
  · calc
      _ = r.tr a*((r.tr e)⁻¹*u*r.tr i)*(r.tr b)⁻¹ := by unfold u;group
      _ = _ := by rw [m,hy];unfold u;rw [hg];group
  · calc
      _ = r.tr a*(r.tr e*u*(r.tr i)⁻¹)*(r.tr b)⁻¹ := by unfold u;group
      _ = _ := by rw [m',hy'];unfold u;rw [hg];group

theorem follow (x : r.box a b c d) (y : r.edge e i j k) :
    r.edge (f a e) (f b i) (f c j) (f d k) := by
  intro g h
  have l (v w s t : A) :
      (f v s = g (f w t)) ↔ s=((r.tr v)⁻¹*g*r.tr w) t := by
    change (r.tr v s = (g*r.tr w) t) ↔ _
    exact (r.tr v).eq_symm_apply.symm
  rw [l,l,← (x g h).1]
  exact y _ (r.move h a b)

open PNP.TriangleSimulation

theorem triangle (s : ℕ) (w x y z : Row A (1+s))
    (rect : ∀ j, r.box (w j) (x j) (y j) (z j))
    (last : r.edge (w ⟨s,by omega⟩) (x ⟨s,by omega⟩)
      (y ⟨s,by omega⟩) (z ⟨s,by omega⟩)) :
    r.edge (shrink f 1 s w 0) (shrink f 1 s x 0)
      (shrink f 1 s y 0) (shrink f 1 s z 0) := by
  induction s with
  | zero => exact last
  | succ s ih =>
    simp only [shrink]
    apply ih _ _ _ _ (fun j => r.push (rect j.castSucc) (rect j.succ))
    exact r.follow (rect ⟨s,by omega⟩) last

include r in
theorem transfer (s : ℕ) (w x y z : ℤ → A)
    (rect : ∀ j, (w j=x j ∧ y j=z j) ∨ (w j=y j ∧ x j=z j))
    (last : w s=y s ∧ x s=z s) :
    apex f s w=apex f s x → apex f s y=apex f s z := by
  have init (j : ℤ) : r.box (w j) (x j) (y j) (z j) := by
    rcases rect j with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b];exact r.horizontal _ _
    · rw [a,b];exact (r.vertical _ _).1
  have tail : r.edge (w s) (x s) (y s) (z s) := by
    rw [last.1,last.2]
    exact (r.vertical _ _).2
  let crop := fun u : ℤ → A => window (1+2*s) u (-(s:ℤ))
  have bound : r.edge (crop w ⟨2*s,by omega⟩) (crop x ⟨2*s,by omega⟩)
      (crop y ⟨2*s,by omega⟩) (crop z ⟨2*s,by omega⟩) := by
    simp only [crop,window,show -(s:ℤ)+↑(2*s:ℕ)=(s:ℤ) by omega]
    exact tail
  have all := r.triangle (2*s) (crop w) (crop x) (crop y) (crop z)
    (fun _ => init _) bound
  exact (all 1 r.one).mp

end Rack
end
end KnotRoundTrip.Next
