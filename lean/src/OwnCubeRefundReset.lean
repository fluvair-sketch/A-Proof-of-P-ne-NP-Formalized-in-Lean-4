import OwnCubeRefundClosing

/-! A one-square return, with no reference to I as an input
of the returning expression. The two input matrices are the
observed driver and the all-ones start table. The residue has
rank at most one and is supported entirely on the common mode. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

variable {p : Bits} {n E u : ℕ}
    (s : Supply) (P : Pairs p n) (z : Bits) (f : Slot E → Input n)

def excess (X : Square E) :=
  X*allOn E-allOn E+(X*allOn E-allOn E)

def recover (X : Square E) := X*X-excess X

theorem surplus (inj : Function.Injective f) :
    excess (driver s P z f)=if z∈Complexity.SAT.language then
      ((4*((2:ℤ)^E-1) : ℤ) : ℝ) • allOn E else 0 := by
  by_cases sat : z∈Complexity.SAT.language
  · rw [ite_eq_left sat,excess,start_positive s P z f inj sat,sub_mul,one_mul,add_mul,all_mul]
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_one,Int.cast_ofNat]
    ring
  rw [ite_eq_right sat,excess,start_negative s P z f inj sat,one_mul,sub_self,zero_add]

theorem restore (inj : Function.Injective f) :
    recover (driver s P z f)=1 := by
  rw [recover,surplus s P z f inj]
  by_cases sat : z∈Complexity.SAT.language
  · have first := start_squared s P z f inj sat
    rw [pulse,pulse,base] at first
    rw [ite_eq_left sat,first,add_sub_cancel_right]
  rw [ite_eq_right sat,start_negative s P z f inj sat,one_mul,sub_zero]

theorem exact_rank (inj : Function.Injective f) (wide : 2≤E) :
    (driver s P z f).rank=2^E ∧
    (excess (driver s P z f)).rank=(if z∈Complexity.SAT.language then 1 else 0) := by
  constructor
  · have full : (driver s P z f*driver s P z f).rank=2^E :=
      (deliver s P z f inj wide (le_refl 2)).2.2.2.1
    have le := Matrix.rank_mul_le_left (driver s P z f) (driver s P z f)
    rw [full] at le
    exact le_antisymm (Matrix.rank_le_width _) le
  rw [surplus s P z f inj]
  by_cases sat : z∈Complexity.SAT.language
  · rw [ite_eq_left sat,ite_eq_left sat]
    have high : 1<(2:ℤ)^E := one_lt_pow₀ (by decide) (by omega)
    apply rank_one (b:=4*((2:ℤ)^E-1))
    · intro i j
      rw [Matrix.smul_apply,smul_eq_mul,allOn,Matrix.of_apply,mul_one]
    positivity
  rw [ite_eq_right sat,ite_eq_right sat,Matrix.rank_zero]

theorem returned (inj : Function.Injective f) (R : Square E) (k : ℕ) :
    (recover (driver s P z f))^k*R=R := by rw [restore s P z f inj,one_pow,one_mul]

theorem rejects_difference (inj : Function.Injective f) {R : Square E}
    (zero : allOn E*R=0) :
    excess (driver s P z f)*R=0 ∧ driver s P z f*(driver s P z f*R)=R := by
  have quiet : excess (driver s P z f)*R=0 := by
    rw [excess,add_mul,sub_mul,mul_assoc,zero,mul_zero,sub_self,add_zero]
  have paid := congrArg (fun X : Square E => X*R) (restore s P z f inj)
  change recover (driver s P z f)*R=1*R at paid
  rw [recover,sub_mul,quiet,sub_zero,one_mul,mul_assoc] at paid
  exact ⟨quiet,paid⟩

theorem signs (inj : Function.Injective f) (sat : z∈Complexity.SAT.language)
    {R : Square E} (zero : allOn E*R=0) :
    changeAtEnd s P z f*R= -R ∧ driver s P z f*R= -R := by
  rw [raw s P z f inj,ite_eq_left sat,start_positive s P z f inj sat,off]
  simp [sub_mul,add_mul,zero]

theorem reissued {f : Slot (3*u) → Input n} (inj : Function.Injective f) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u,
      w.run=Switch.run s P z f (n+n+1) ∧ material w.first=0 ∧
      material w.second=recover (driver s P z f) ∧
      w.first.G+w.second.G=0 ∧ w.first.L=0 ∧ w.second.L=0 ∧
      ∀ q, w.precise q ∧ w.charge q=q*2^(3*u) := by
  have integer : Dyadic 0 (recover (driver s P z f)) := by
    rw [restore s P z f inj];exact integer_I _
  obtain ⟨w,run,a,b,g,l,r,acc,price⟩ := identity_bill s _ integer _ (final_run s P z f inj)
  have zero : 1-recover (driver s P z f)=0 := by rw [restore s P z f inj,sub_self]
  refine ⟨w,run,a,b,g.trans zero,l,r,fun q => ⟨(acc q).mpr ?_,(price q).2.2⟩⟩
  rw [zero]
  exact fun _ _ => ⟨0,by simp⟩

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.surplus
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.restore
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.exact_rank
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.returned
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.rejects_difference
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.signs
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.reissued
