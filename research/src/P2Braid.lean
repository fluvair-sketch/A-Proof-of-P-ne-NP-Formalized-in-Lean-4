import P2Price
import LFinal

/-! Place the compulsory unit in the second transfer. Use a negative
first excursion and a positive return; remove one K15 unit on that
return. In any group this gives a conjugate of the inverse old word.
For determinant-one two-dimensional representations the trace itself
is preserved. -/
namespace KnotRoundTrip.Next.Reverse
open Complexity BarrierRoundTrip
open Stars (W)
open Thread (Built)
open Plain (sound price)
open Register (Gate)
open scoped Classical
noncomputable section
variable {x y : W} {D : Gate} {G : Type} [Group G]

def backward (X F : G) (D : Gate) (x : W) :=
  (X^(lastSet D x).card)⁻¹ * F * X^(firstSet D x).card * X⁻¹ * F⁻¹

theorem factor (b : Built x y) (s : sound x y (D x)) (X F : G) :
    backward X F D x=JointLink.Artin.tie ((X^(lastSet D x).card)⁻¹) F := by
  rw [backward,(original b s).1,pow_succ,JointLink.Artin.tie];group

theorem conjugate (b : Built x y) (s : sound x y (D x)) (X F : G) :
    let u := X^(lastSet D x).card
    backward X F D x=u⁻¹*(JointLink.route X F x y (norm D x))⁻¹*u := by
  rw [factor b s,JointLink.wired b (preserves b s),←agreement b]
  dsimp only [JointLink.Artin.tie];group

theorem cancel (b : Built x y) (s : sound x y (D x)) (X F : G) :
    backward X F D x=1 ↔ JointLink.route X F x y (norm D x)=1 := by
  let u := X^(lastSet D x).card
  let v := JointLink.route X F x y (norm D x)
  have e : backward X F D x=u⁻¹*v⁻¹*u := conjugate b s X F
  rw [e]
  change u⁻¹*v⁻¹*u=1 ↔ v=1
  constructor
  · intro q
    apply inv_eq_one.mp
    calc
      v⁻¹=u*(u⁻¹*v⁻¹*u)*u⁻¹ := by group
      _ = 1 := by rw [q];group
  intro q;rw [q];group

theorem detect (b : Built x y) (s : sound x y (D x)) (r : ℕ) :
    let X := JointLink.x0
    let F := JointLink.Artin.lock X JointLink.y0 r
    (backward X F D x≠1 ↔ ∃ a, returned D x a) ∧
    (backward X 1 D x=1) := by
  dsimp only
  rw [Ne,cancel b s,cancel b s,JointLink.blank b]
  exact ⟨(JointLink.three b (preserves b s) r).1.trans (amounts b s).2.2.1,rfl⟩

namespace MatrixTest
open Matrix JointLink
variable {R : Type} [CommRing R]
theorem anti (u v : Mat R) : lie (adj u) v= -lie u v := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp only [lie,Matrix.sub_apply,Matrix.neg_apply,mul_apply,Fin.sum_univ_two,adj] <;>
    simp <;> ring

theorem unchanged (u v : Mat R) (h : det u=1) (k : det v=1) :
    trace (bracket (adj u) v)=trace (bracket u v) := by
  have e := determinant (adj u) v (unit_det _ h) k
  have f := determinant u v h k
  rw [anti,det_neg,Fintype.card_fin,show (-1:R)^2=1 by ring,one_mul,←f] at e
  simpa only [deficit,sub_add_cancel] using congrArg (fun z : R => z+2) e

def backJoint (a b : Mat R) (m r : ℕ) := bracket (adj (a^m)) (motor a b r)

theorem value_same {q v : R} (inv : q*v=1) (m r : ℕ) :
    q+v+trace (backJoint (JointLink.first q v) (JointLink.second q v) m r)=
    polynomial (q+v-2) m r := by
  have d := data inv
  have a : det (JointLink.first q v ^m)=1 := by rw [det_pow,d.1,one_pow]
  rw [backJoint,unchanged _ _ a (JointLink.safe d.1 d.2.1 _)]
  exact formula inv _ _

theorem alex_same {q v : R} (inv : q*v=1) (m r : ℕ) :
    det (1-backJoint (JointLink.first q v) (JointLink.second q v) m r)=
    -seq (q+v-2) m^2*seed (q+v-2) r := by
  have d := data inv
  have a : det (JointLink.first q v ^m)=1 := by rw [det_pow,d.1,one_pow]
  have c := JointLink.safe d.1 d.2.1 r
  have law (u : Mat R) : det (1-u)=1-trace u+det u := by
    simp [det_fin_two,trace,Fin.sum_univ_two];ring
  rw [←alex inv m r,law,law,backJoint,joint,closed (unit_det _ a) c,
    closed a c,unchanged _ _ a c]

end MatrixTest
end
end KnotRoundTrip.Next.Reverse
