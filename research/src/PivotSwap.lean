import PivotLink
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Swapping the two old target orders acts by a specific
homeomorphism. Within the realized link its linear interpolation
stays inside, and fixes the diagonal at every time. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Finset
open scoped Classical
noncomputable section
variable {U B E S T W : Finset Bits} {z : Bool → Bits} {p c r : Bits} {b : Bool}
open unitInterval
open scoped ContinuousMap

def exchange (x : Coords S) : Coords S := (x.1,x.2.2,x.2.1)
def mix (t : ℝ) (x : Coords S) : Coords S :=
  (x.1,(1-t)*x.2.1+t*x.2.2,(1-t)*x.2.2+t*x.2.1)

theorem exchange_twice (x : Coords S) : exchange (exchange x)=x := rfl
theorem mix_start (x : Coords S) : mix 0 x=x := by simp [mix]
theorem mix_stop (x : Coords S) : mix 1 x=exchange x := by simp [mix,exchange]
theorem mid_fixed (x : Coords S) : exchange (mix (1/2) x)=mix (1/2) x := by
  simp only [mix,exchange,Prod.mk.injEq,true_and];constructor <;> ring
theorem fixed_mix (x : Coords S) (h : exchange x=x) (t : ℝ) : mix t x=x := by
  have y : x.2.2=x.2.1 := congrArg (fun z => z.2.1) h
  rw [mix,y]
  have d : (1-t)*x.2.1+t*x.2.1=x.2.1 := by ring
  rw [d]
  exact Prod.ext rfl (Prod.ext rfl y.symm)

theorem mix_ok (g : Strip p B E z S) {x : Coords S} (h : x∈space p S E z)
    {t : ℝ} (lo : 0≤t) (hi : t≤1) : mix t x∈space p S E z := by
  obtain ⟨⟨a,b,c,h⟩,u⟩ := (geometry g x).mp h
  have y := sub_nonneg.mpr hi
  apply (geometry g _).mpr
  refine ⟨⟨a,add_nonneg (mul_nonneg y b) (mul_nonneg lo c),
    add_nonneg (mul_nonneg y c) (mul_nonneg lo b),?_⟩,?_⟩
  · simp only [mix];linarith
  rcases u with d|⟨e,f⟩
  · exact .inl d
  right;simp [mix,e,f]

theorem mix_cont : Continuous (fun u : ℝ × Coords S => mix u.1 u.2) := by
  unfold mix
  fun_prop

variable (g : Strip p B E z S)
def flipMap (g : Strip p B E z S) : ↥(space p S E z) ≃ₜ ↥(space p S E z) where
  toFun x := ⟨exchange x.val,mix_stop x.val ▸ mix_ok g x.2 zero_le_one le_rfl⟩
  invFun x := ⟨exchange x.val,mix_stop x.val ▸ mix_ok g x.2 zero_le_one le_rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by unfold exchange;fun_prop
  continuous_invFun := by unfold exchange;fun_prop

def flipC (g : Strip p B E z S) : C(↥(space p S E z),↥(space p S E z)) :=
  ⟨flipMap g,(flipMap g).continuous⟩

theorem homotopic (g : Strip p B E z S) :
    (ContinuousMap.id _).Homotopic (flipC g) := by
  let X := ↥(space p S E z)
  let h := fun u : I × X => mix u.1.val u.2.val
  have j : Continuous h :=
    mix_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have y (u : I × X) : h u∈space p S E z := mix_ok g u.2.2 u.1.2.1 u.1.2.2
  exact ⟨⟨⟨fun u => ⟨h u,y u⟩,j.subtype_mk _⟩,fun x => Subtype.ext (mix_start x.val),
    fun x => Subtype.ext (mix_stop x.val)⟩⟩

end
end KnotRoundTrip.Next.Shore.Pivot
