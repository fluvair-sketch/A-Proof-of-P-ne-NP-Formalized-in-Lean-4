import PanelSweep

/-! The model simplex and its boundary. The boundary is homeomorphic to the unit circle by the explicit gauge already used in the old pointed calculation. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

namespace Geo
open unitInterval
open scoped ContinuousMap
variable {L : Layout n m} {H : Sheet n} {e : Test n} {s : Bool}
    {p q : Space n m} {u v : Port n m}

abbrev Triple := Lane → ℝ
def mass (v : Triple) := v 0+v 1+v 2
def triangle (b : Bool) : Set Triple :=
  {v | (∀ i, 0≤v i) ∧ mass v=1 ∧ (b=true → ∃ i, v i=0)}
abbrev D (b : Bool) := ↥(triangle b)
theorem large {b : Bool} (p : D b) : ∃ i, 1/3≤p.val i := by
  by_contra! h
  have r := p.2.2.1
  unfold mass at r
  linarith [h 0,h 1,h 2]
def segment (p q : Triple) (t : I) : Triple := fun i => mix t.val (p i) (q i)
theorem connects {p q : Triple} {b : Bool}
    (x : p∈triangle b) (y : q∈triangle b)
    (k : b=true → ∃ i, p i=0 ∧ q i=0) (t : I) : segment p q t∈triangle b := by
  refine ⟨fun i => mix_pos t.2 (x.1 i) (y.1 i),?_,?_⟩
  · have r : mass (segment p q t)=mix t.val (mass p) (mass q) := by
      unfold mass segment mix;ring
    rw [r,x.2.1,y.2.1,mix_diag]
  intro h
  obtain ⟨i,g,f⟩ := k h
  exact ⟨i,by rw [segment,g,f,mix_diag]⟩
def centre : D false := ⟨fun _ => 1/3,by norm_num [triangle,mass]⟩
theorem flat : ContractibleSpace (D false) := by
  apply Seam.contracts (a:=centre)
  refine ⟨fun v => segment v.2.val centre.val v.1,?_,
    fun v => connects v.2.2 centre.2 (by simp) v.1,?_,?_⟩
  · apply continuous_pi
    intro i
    have t : Continuous (fun v : I × D false => v.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have a : Continuous (fun v : I × D false => v.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub t).mul a).add (t.mul continuous_const)
  · intro w;funext i;exact mix_left _ _
  · intro w;funext i;exact mix_right _ _

open Spot.Ordered.Screen (xy xy_re xy_im)
def chart (v : Triple) := xy (3*v 1-1) (3*v 2-1)
def embed (z : ℂ) : Triple :=
  fun i => if i=0 then (1-z.re-z.im)/3 else if i=1 then (1+z.re)/3 else (1+z.im)/3
theorem visible (v : D true) : Apex.gauge (chart v.val)=1 := by
  have a:=v.2.1 0
  have b:=v.2.1 1
  have c:=v.2.1 2
  have r:=v.2.2.1
  unfold mass at r
  rw [Apex.measured,chart,xy_re,xy_im]
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  obtain ⟨i,z⟩ := v.2.2.2 rfl
  fin_cases i
  · change v.val 0=0 at z
    exact .inr (.inr (by linarith))
  · change v.val 1=0 at z
    exact .inl (by linarith)
  · change v.val 2=0 at z
    exact .inr (.inl (by linarith))
theorem region (z : Apex.Rim) : embed z.val∈triangle true := by
  obtain ⟨a,b,c,d⟩ := (Apex.measured _).mp z.2
  refine ⟨?_,?_,fun _ => ?_⟩
  · intro i
    unfold embed
    split_ifs <;> linarith
  · norm_num [mass,embed];ring
  rcases d with d|d|d
  · use 1;norm_num [embed];linarith
  · use 2;norm_num [embed];linarith
  · use 0;norm_num [embed];linarith
def rim : D true ≃ₜ Apex.Rim where
  toFun v := ⟨chart v.val,visible v⟩
  invFun z := ⟨embed z.val,region z⟩
  left_inv := by
    intro v
    have a:=v.2.2.1
    unfold mass at a
    apply Subtype.ext
    change embed (chart v.val)=v.val
    funext i
    fin_cases i <;> norm_num [embed,chart,xy_re,xy_im]
    linarith
  right_inv := by
    intro z
    apply Subtype.ext
    change chart (embed z.val)=z.val
    norm_num [chart,embed,Complex.ext_iff,xy_re,xy_im]
    constructor <;> ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    have m (i : Lane) : Continuous (fun v : D true => v.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    unfold chart xy
    exact (Complex.continuous_ofReal.comp ((continuous_const.mul (m 1)).sub continuous_const)).add
      ((Complex.continuous_ofReal.comp ((continuous_const.mul (m 2)).sub continuous_const)).mul continuous_const)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    unfold embed;split_ifs <;> fun_prop
def circle : D true ≃ₜ Apex.Ring := rim.trans Apex.radial
theorem shape (b : Bool) : ContractibleSpace (D b) ↔ b=false := by
  cases b
  · exact ⟨fun _ => rfl,fun _ => flat⟩
  exact ⟨fun g => (Apex.essential (circle.toHomotopyEquiv.contractibleSpace_iff.mp g)).elim,
    fun x => (Bool.false_ne_true x.symm).elim⟩

end Geo

end
end KnotRoundTrip.Next.Shore.Panel
