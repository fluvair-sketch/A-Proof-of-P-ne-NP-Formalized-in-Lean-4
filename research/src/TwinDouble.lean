import TwinClean

/-! Exact two-arm identity after the compulsory shared price is
removed on the right. The remaining commutator is the product of
the left commutator and one of its conjugates. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Built Public)
open Stars (W)
open Register (Gate)
open JointLink (x0 y0)
open JointLink.Artin (lock tie)
open scoped Classical
noncomputable section
variable {g : W → W} {D : Gate} {m : W} {G : Type} [Group G]

def leftCount (D : Gate) (m : W) :=
  (Reverse.lastSet (Center.atCenter D m) (text m false)).card
def leftWord (X F : G) (D : Gate) (m : W) :=
  Reverse.backward X F (Center.atCenter D m) (text m false)
def leftValue (D : Gate) (m : W) (j : ℕ) := JointLink.chart (leftCount D m) j

theorem doubles (b : ∀ x, Built x (g x)) (s : Center.safe g paths D) (v : known m) :
    excess (cleanTable D) m = 2*leftCount (cleanTable D) m := by
  obtain ⟨_,l,_,_,_,q⟩ := twice b s v
  have t := (Reverse.original (D:=Center.atCenter (cleanTable D) m)
    (b (text m false)) (sound_clean b s m _ (arm m false))).2.2.1
  unfold Center.observed at l
  unfold leftCount;omega

theorem group_law (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    (v : known m) (X F : G) :
    let d := cleanTable D
    let u := (X^leftCount d m)⁻¹
    let w := leftWord X F d m
    corrected X F d m=u*w*u⁻¹*w := by
  have yes := (middle_sat m).mp ((ThreeSAT.mem_language_iff_witness _).mpr ⟨[],v⟩)
  let d := cleanTable D
  have a : Plain.sound (text m false) (g (text m false)) (Center.atCenter d m (text m false)) :=
    sound_clean b s m _ (arm m false)
  dsimp only
  rw [reduced b (sound_clean b s) yes,doubles b s v,mul_comm 2,pow_mul,leftWord,
    Reverse.factor (b _) a]
  unfold d leftCount tie
  group

theorem paired_value (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    (v : known m) (r : ℕ) :
    let d := cleanTable D
    (polynomial d m r).eval (-4)=4*(leftValue d m r).eval (-4) ∧
    (corrected x0 (lock x0 y0 r) d m=1 ↔ leftWord x0 (lock x0 y0 r) d m=1) := by
  let d := cleanTable D
  let A := Center.atCenter d m
  have a : Plain.sound (text m false) (g (text m false)) (A (text m false)) :=
    sound_clean b s m _ (arm m false)
  have yes := (middle_sat m).mp ((ThreeSAT.mem_language_iff_witness _).mpr ⟨[],v⟩)
  have R := (sees b (sound_clean b s) yes r).1
  have L := ((Reverse.detect (b _) a r).1.trans
    (Reverse.amounts (b _) a).2.2.1.symm)
  have t : price g d m=2*Center.observed g d m (text m false)+1 := (twice b s v).2.2.2.1
  constructor
  · dsimp only [polynomial,leftValue]
    rw [JointLink.minus,JointLink.minus,doubles b s v]
    push_cast
    ring
  apply not_iff_not.mp
  exact R.trans ((show 5≤price g d m ↔ 3≤Center.observed g d m (text m false) from by
    have odd : Center.observed g d m (text m false)+1=2*factorCount D m := (twice b s v).2.1
    rw [t]
    exact (by intro c n h;omega : ∀ c n : ℕ, c+1=2*n → (5≤2*c+1 ↔ 3≤c)) _ _ odd).trans L.symm)

namespace Algebra
open Matrix JointLink
variable {R : Type} [CommRing R]

/-- Entire determinant-one trace polynomial, not a comparison only
at q = -1. A zero factor at a particular parameter need not preserve
a numerical nonzero test at that parameter. -/
theorem twice_trace {u f : Mat R} (hu : det u=1) (hf : det f=1) (a : ℕ) :
    deficit (adj (u^(2*a))) f = (trace (u^a))^2 * deficit (adj (u^a)) f := by
  have h (n : ℕ) : det (u^n)=1 := by rw [det_pow,hu,one_pow]
  have eq (n : ℕ) : deficit (adj (u^n)) f=deficit (u^n) f := by
    rw [deficit,deficit,Reverse.MatrixTest.unchanged _ _ (h n) hf]
  rw [eq,eq,mul_comm 2 a,pow_mul,JointLink.stretch (h a) hf 2]
  simp only [seq,sub_add_cancel,mul_one,sub_zero]

theorem polynomial_identity (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    (v : known m) {q t : R} (inv : q*t=1) (r : ℕ) :
    let d := cleanTable D
    let l := leftCount d m
    let z := q+t-2
    JointLink.polynomial z (excess d m) r-(z+4) =
      (trace (JointLink.first q t ^l))^2*(JointLink.polynomial z l r-(z+4)) := by
  let d := cleanTable D
  let a := leftCount d m
  let z := q+t-2
  let X := JointLink.first q t
  let Y := JointLink.second q t
  have j := JointLink.data inv
  have h (n : ℕ) : JointLink.polynomial z n r-(z+4)=
      deficit (adj (X^n)) (motor X Y r) := by
    have e := Reverse.MatrixTest.value_same inv n r
    change JointLink.polynomial (q+t-2) n r-((q+t-2)+4)=_
    rw [←e,Reverse.MatrixTest.backJoint,deficit]
    unfold X Y;ring
  change JointLink.polynomial z (excess d m) r-(z+4)=
    (trace (X^a))^2*(JointLink.polynomial z a r-(z+4))
  rw [h,h,show excess d m=2*a from doubles b s v]
  exact twice_trace j.1 (JointLink.safe j.1 j.2.1 _) _
end Algebra
end
end KnotRoundTrip.Next.Twin
