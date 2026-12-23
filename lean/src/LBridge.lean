import LOrder
import LPicture

/-! Relate the actual group word to the matrix recurrence. The
determinant-one proof constructs real inverse matrices in the algebra
over R. In particular, there are integral separating representations. -/
namespace KnotRoundTrip.Next.JointLink
open Matrix
noncomputable section
variable {R : Type} [CommRing R]
variable {u v : (Mat R)ˣ}

theorem inverse (h : det (u:Mat R)=1) : (↑(u⁻¹) : Mat R)=adj ↑u := by
  calc
    _ = (↑(u⁻¹) : Mat R)*(↑u*adj ↑u) := by rw [(both _ h).1,mul_one]
    _ = _ := by rw [← mul_assoc,Units.inv_mul,one_mul]

theorem expand (h : det (u:Mat R)=1) (k : det (v:Mat R)=1) :
    (↑(Artin.tie u v) : Mat R)=bracket ↑u ↑v := by
  simp only [Artin.tie,Units.val_mul,inverse h,inverse k,bracket]

theorem locking (h : det (u:Mat R)=1) (k : det (v:Mat R)=1) (r : ℕ) :
    (↑(Artin.lock u v r) : Mat R)=motor ↑u ↑v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have a : det (↑(Artin.lock u v r) : Mat R)=1 := by rw [ih];exact safe h k r
    rw [Artin.lock,expand h a,ih,motor]

theorem interpreted (h : det (u:Mat R)=1) (k : det (v:Mat R)=1) (m r : ℕ) :
    (↑(Artin.loop u v m r) : Mat R)=joint ↑u ↑v m r := by
  have a : det (↑(Artin.lock u v r) : Mat R)=1 := by rw [locking h k];exact safe h k r
  have power : (↑(u^m) : Mat R)=(u : Mat R)^m := by
    induction m with
    | zero => rw [pow_zero,Units.val_one,pow_zero]
    | succ m ih => rw [pow_succ,Units.val_mul,ih,pow_succ]
  have b : det (↑(u^m) : Mat R)=1 := by rw [power,det_pow,h,one_pow]
  rw [Artin.loop,expand b a,locking h k,power,joint]

def x0 := invertible (first (-1:ℤ) (-1)) (data (by decide)).1
def y0 := invertible (second (-1:ℤ) (-1)) (data (by decide)).2.1
theorem witness (m r : ℕ) :
    (Artin.loop x0 y0 m r=1 ↔ m=0) ∧
    trace ((Artin.loop x0 y0 m r : (Mat ℤ)ˣ) : Mat ℤ)-2=(m:ℤ)^2*16^(2^r) := by
  have t : trace ((Artin.loop x0 y0 m r : (Mat ℤ)ˣ) : Mat ℤ)-2 = value (-1:ℤ) (-1) m r := by
    have i : det (x0 : Mat ℤ)=1 := (data (show (-1:ℤ)*(-1)=1 by decide)).1
    have j : det (y0 : Mat ℤ)=1 := (data (show (-1:ℤ)*(-1)=1 by decide)).2.1
    rw [interpreted i j,value]
    change trace (joint (first (-1:ℤ) (-1)) (second (-1) (-1)) m r)-2=_
    ring
  refine ⟨⟨?_,?_⟩,t.trans ((readout m r).1.symm.trans (minus m r))⟩
  · intro h
    apply (readout m r).2.mp
    rw [←t,h,Units.val_one]
    simp [trace]
  rintro rfl
  simp [Artin.loop,Artin.tie]

theorem all (m r : ℕ) :
    (∀ (G : Type) [Group G] (x y : G), Artin.loop x y m r=1) ↔ m=0 := by
  constructor
  · exact fun h => (witness m r).1.mp (h _ x0 y0)
  rintro rfl G _ x y
  simp [Artin.loop,Artin.tie]

end
end KnotRoundTrip.Next.JointLink
