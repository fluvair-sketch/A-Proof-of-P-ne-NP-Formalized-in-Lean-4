import ApexGauge
import ApexLink

/-! A deformation retraction onto the triangle boundary. The
interior of the corresponding face is unavailable precisely in
strict mode on the right. The normal coordinate is discarded. -/
namespace KnotRoundTrip.Next.Shore.Apex
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {m s t h x y l : Bool} {a : TotalAssignment}

open unitInterval
open scoped ContinuousMap

open Spot.Ordered.Screen (xy xy_re xy_im xy_c)
def chart (p : Point) := xy (3*p.2.1-1) (3*p.2.2.2.2-1)
def embed (z : ℂ) : Point := ((1-z.re-z.im)/3,(1+z.re)/3,0,0,(1+z.im)/3)
abbrev Strict := ↥(link true true)

theorem on_rim {p : Point} (u : p∈link true true) : gauge (chart p)=1 := by
  obtain ⟨t,h,x,y,l⟩ := p
  obtain ⟨⟨a,b,c,d,e⟩,r,v⟩ := u
  rw [literal] at v
  simp only [mass] at r
  rw [measured,chart,xy_re,xy_im]
  dsimp only
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  by_cases j : h=0
  · exact Or.inl (by linarith)
  obtain ⟨s,w,k⟩ := v j
  rcases k rfl rfl with p|q
  · exact .inr (.inr (by linarith))
  exact .inr (.inl (by linarith))

theorem to_link (z : Rim) : embed z.val∈link true true := by
  obtain ⟨a,b,c,h⟩ := (measured _).mp z.2
  refine ⟨?_,?_,?_⟩
  · simp only [positive,embed]
    exact ⟨by linarith,by linarith,le_rfl,le_rfl,by linarith⟩
  · simp only [mass,embed];ring
  rw [embed,literal]
  intro y
  refine ⟨rfl,rfl,fun _ _ => ?_⟩
  rcases h with e|e|e
  · exact (y (by linarith)).elim
  · right;linarith
  left;linarith

theorem land (z : ℂ) : chart (embed z)=z := by
  simp only [chart,embed,Complex.ext_iff,xy_re,xy_im]
  constructor <;> ring
theorem returns (p : Strict) : drop 1 p.val=embed (chart p.val) := by
  have h := p.2.2.1
  simp only [drop,embed,chart,xy_re,xy_im,one_mul,sub_self,zero_mul,Prod.mk.injEq]
  simp only [mass] at h
  refine ⟨by linarith,by linarith,?_,?_,by linarith⟩ <;> trivial

def forward : C(Strict,Rim) :=
  ⟨fun p => ⟨chart p.val,on_rim p.2⟩,by
    apply Continuous.subtype_mk
    unfold chart
    apply xy_c <;> fun_prop⟩
def reverse : C(Rim,Strict) :=
  ⟨fun z => ⟨embed z.val,to_link _⟩,by unfold embed;fun_prop⟩

def reduction : Strict ≃ₕ Rim where
  toFun := forward
  invFun := reverse
  left_inv := by
    symm
    exact Flags.sweep (fun u : I×Strict => drop u.1.val u.2.val)
      (by unfold drop;fun_prop) (fun u => within u.2.2 u.1)
      (fun p => starts p.val) returns
  right_inv := by
    have k : forward.comp reverse=ContinuousMap.id _ :=
      ContinuousMap.ext fun z => Subtype.ext (land z.val)
    rw [k]

end
end KnotRoundTrip.Next.Shore.Apex
