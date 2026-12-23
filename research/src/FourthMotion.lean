import FourthCentre

/-! Moving a single forced zero while fixing every boundary value. All formulas below depend continuously on the centre chosen in the open triangular face. No algorithmic state is required to execute this homotopy. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

namespace Collision
open Apex (Point)
open unitInterval
open scoped ContinuousMap ComplexConjugate
variable {S : Set Point} {r : ℤ} {b s : Bool} {ε δ : ℝ}

open Spot.Ordered.Screen (xy xy_re xy_im)
def depth (p : Point) := 1-Apex.gauge (Apex.chart p)
def relocate (q p : Point) :=
  (denom (Apex.chart p))⁻¹ • (Apex.chart p - (depth p/depth q) • Apex.chart q)
def inside (q : Point) := 0<q.1 ∧ 0<q.2.1 ∧ q.2.2.1=0 ∧ q.2.2.2.1=0 ∧
  0<q.2.2.2.2 ∧ Apex.mass q=1
variable {p q : Point}

theorem depth_nonneg (h : p∈Apex.link b s) : 0≤depth p := by
  rcases p with ⟨t,g,u,v,l⟩
  obtain ⟨⟨a,c,e,f,k⟩,m,_⟩ := h
  unfold Apex.mass at m
  rw [depth,sub_nonneg,Apex.gauge,Apex.chart,xy_re,xy_im,max_le_iff,max_le_iff]
  dsimp only
  exact ⟨by linarith,by linarith,by linarith⟩
theorem positive_depth (h : inside q) : 0<depth q := by
  rcases q with ⟨t,g,u,v,l⟩
  obtain ⟨a,c,e,f,k,m⟩ := h
  unfold Apex.mass at m
  rw [depth,sub_pos,Apex.gauge,Apex.chart,xy_re,xy_im,max_lt_iff,max_lt_iff]
  dsimp only
  exact ⟨by linarith,by linarith,by linarith⟩
theorem centre_in : inside centre := by norm_num [inside,centre,Apex.mass]
theorem valid (h : inside q) : q∈Apex.link b s ↔ ¬(b=true ∧ s=true) := by
  rcases q with ⟨t,g,u,v,l⟩
  obtain ⟨a,c,e,f,k,m⟩ := h
  change u=0 at e
  change v=0 at f
  unfold Apex.link
  simp only [Set.mem_ofPred_eq,Apex.literal]
  have y : Apex.positive (t,g,u,v,l) := ⟨a.le,c.le,by linarith,by linarith,k.le⟩
  rw [and_iff_right y,and_iff_right m,Apex.wall]
  simp [e,f,c.ne',a.ne',k.ne']
theorem within (h : inside q) (x : W) :
    q∈surface (middle x) true ↔ x∈SAT.language := by
  rw [shape,valid h,mark];simp
theorem chart_unique (h : inside q) (v : p∈Apex.link b s)
    (e : Apex.chart p=Apex.chart q) : p=q := by
  rcases p with ⟨t,g,x,y,l⟩
  rcases q with ⟨a,j,r,u,k⟩
  obtain ⟨_,c,d,f,_,m⟩ := h
  obtain ⟨_,n,w⟩ := v
  rw [Apex.literal] at w
  rw [Apex.chart,Apex.chart,Complex.ext_iff,xy_re,xy_im,xy_re,xy_im] at e
  dsimp only at e
  obtain ⟨i,b,_⟩ := w (by linarith)
  unfold Apex.mass at n m
  simp only [Prod.mk.injEq]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
theorem solve (h : inside q) (v : p∈Apex.link b s)
    (e : Apex.chart p=(depth p/depth q) • Apex.chart q) : p=q := by
  have a := positive_depth h
  have t : 0<depth p := by
    apply lt_of_le_of_ne (depth_nonneg v)
    intro no
    rw [←no,zero_div,zero_smul] at e
    have one : depth p=1 := by simp [depth,e,Apex.gauge]
    linarith
  have k := div_pos t a
  have y : Apex.gauge (Apex.chart p)=(depth p/depth q)*Apex.gauge (Apex.chart q) := by
    exact (congrArg Apex.gauge e).trans (Apex.gauge_hom _ k)
  have w : depth p=(depth p/depth q)*depth q := (div_mul_cancel₀ _ a.ne').symm
  have f : depth p/depth q=1 := by
    have j (z) : depth z+Apex.gauge (Apex.chart z)=1 := sub_add_cancel _ _
    calc
      _ = (depth p/depth q)*(depth q+Apex.gauge (Apex.chart q)) := by rw [j,mul_one]
      _ = 1 := by rw [mul_add,←w,←y,j]
  rw [f,one_smul] at e
  exact chart_unique h v e

theorem unique_zero (h : inside q) (v : p∈Apex.link b s) :
    relocate q p=0 ↔ p=q := by
  rw [relocate,smul_eq_zero,or_iff_right (inv_ne_zero (positive _).ne'),sub_eq_zero]
  exact ⟨solve h v,fun e => by rw [e,div_self (positive_depth h).ne',one_smul]⟩
theorem fixed (q : Point) (z : Apex.Ring) : relocate q (rim z)=z.val := by
  have w : depth (rim z)=0 := by rw [depth,rim,Apex.land,(Apex.mark z).2,sub_self]
  rw [relocate,w,zero_div,zero_smul,sub_zero]
  exact disk_rim _
theorem relocate_c {X : Type} [TopologicalSpace X] {f g : X → Point}
    (c : Continuous f) (d : Continuous g) (h : ∀ t, inside (f t)) :
    Continuous (fun t => relocate (f t) (g t)) := by
  have u : Continuous Apex.chart := by unfold Apex.chart;apply Spot.Ordered.Screen.xy_c <;> fun_prop
  have a : Continuous depth := by
    have v : Continuous Apex.gauge := by unfold Apex.gauge;fun_prop
    exact continuous_const.sub (v.comp u)
  have k : Continuous denom := by unfold denom Apex.gauge;fun_prop
  exact (((k.comp u).comp d).inv₀ (fun t => (positive _).ne')).smul
    ((u.comp d).sub (((a.comp d).div (a.comp c) (fun t => (positive_depth (h t)).ne')).smul (u.comp c)))

end Collision

end
end KnotRoundTrip.Next.Fourth
