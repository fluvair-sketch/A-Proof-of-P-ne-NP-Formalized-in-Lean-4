import FourthBoundary
import ScreenOdd

/-! An ordered separation vector is a continuous square root of the discriminant. The choice of which point is first is possible precisely at even exponent when a nonzero extension exists. No naming of the two points is required for the discriminant itself. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Apex (Point)
open Spot.Ordered.Screen (path_lift advance angular adv_unique angular_inj)
open unitInterval
open scoped ContinuousMap Real
variable {S : Set Point} {r : ℤ}

def ordered (S : Set Point) (r : ℤ) :=
  ∃ (inside : ∀ z, rim z∈S) (f : C(↥S,ℂ)), (∀ p, f p≠0) ∧
    ∀ z : Apex.Ring, (f ⟨rim z,inside z⟩)^2=z.val^r

theorem power {v : I → ℂ} (h : Continuous v) (n : ∀ t, v t≠0) (e : v 1=v 0)
    (s : ∀ t, v t^2=trace r t) : ∃ k : ℤ, r=2*k := by
  obtain ⟨d,u,c,w,rfl⟩ := path_lift h n
  have g : Complex.exp (u 1)=Complex.exp (u 0) := by rw [w,w,e]
  obtain ⟨k,p⟩ := Complex.exp_eq_one_iff.mp (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp g)
  have a : advance (trace r) (angular (2*(2*k))) := by
    refine ⟨fun t => u t+u t,c.add c,?_,?_⟩
    · intro t;rw [Complex.exp_add,w,←pow_two,s]
    have z := congrArg (fun a : ℂ => a+a) p
    rw [angular];push_cast
    linear_combination z
  have t := angular_inj (adv_unique (advance_power r) a)
  exact ⟨k,by omega⟩

theorem name_test (m s : Bool) (r : ℤ) :
    ordered (Apex.link m s) r ↔ extendsOver (Apex.link m s) r ∧ (∃ k : ℤ, r=2*k) := by
  constructor
  · rintro ⟨i,f,n,h⟩
    let u (t : I) : ↥(Apex.link m s) := ⟨rim (Apex.path t),i _⟩
    have c : Continuous u := (rim_c.comp Apex.path_c).subtype_mk _
    refine ⟨⟨i,⟨fun p => f p^2,f.continuous.pow 2⟩,fun p => pow_ne_zero _ (n p),h⟩,
      power (f.continuous.comp c) (fun t => n (u t)) ?_ (fun t => h (Apex.path t))⟩
    exact congrArg f (Subtype.ext (congrArg rim Apex.lap.symm) : u 1=u 0)
  rintro ⟨g,k,rfl⟩
  have a : extendsOver (Apex.link m s) k := by
    rw [classification] at g ⊢
    exact g.imp_left fun e => by omega
  obtain ⟨i,f,n,h⟩ := a
  refine ⟨i,f,n,fun z => ?_⟩
  rw [h,mul_comm,zpow_mul]
  simp

theorem actual_names (x : W) (s : Bool) (r : ℤ) :
    ordered (surface (middle x) s) r ↔
      (r=0 ∨ (x∉SAT.language ∧ s=true)) ∧ r%2=0 := by
  rw [shape,name_test,classification,mark,decide_eq_true_eq]
  exact and_congr Iff.rfl ⟨fun ⟨k,h⟩ => by omega,fun h => ⟨r/2,by omega⟩⟩

end
end KnotRoundTrip.Next.Fourth
