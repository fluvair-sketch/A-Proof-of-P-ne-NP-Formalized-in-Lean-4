import ScreenLog

/-! Additivity of the actual logarithm increment under Path.trans. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open unitInterval
open scoped Real Topology
noncomputable section

theorem adv_stack {T : Type*} [TopologicalSpace T] (F : T → ℂ) {x y z : T}
    (f : _root_.Path x y) (g : _root_.Path y z) {a b : ℂ}
    (p : advance (F ∘ f) a) (q : advance (F ∘ g) b) :
    advance (F ∘ f.trans g) (a+b) := by
  obtain ⟨u,c,h,rfl⟩ := p
  obtain ⟨v,k,e,rfl⟩ := q
  let d := u 1-v 0
  have z0 : Complex.exp d=1 :=
    Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (by rw [h,e];simp)
  let A : _root_.Path (u 0) (u 1) := ⟨⟨u,c⟩,rfl,rfl⟩
  let B : _root_.Path (u 1) (v 1+d) := ⟨⟨fun t => v t+d,k.add continuous_const⟩,
    by change v 0+(u 1-v 0)=u 1;ring,rfl⟩
  have left (t) : Complex.exp (A t)=F (f t) := h t
  have right (t) : Complex.exp (B t)=F (g t) := by
    change Complex.exp (v t+d)=_
    rw [Complex.exp_add,e,z0,mul_one];rfl
  refine ⟨A.trans B,(A.trans B).continuous,?_,?_⟩
  · intro t
    simp only [Function.comp_apply,_root_.Path.trans_apply]
    split
    · exact left _
    exact right _
  rw [_root_.Path.target,_root_.Path.source]
  unfold d;ring

theorem adv_const {z : ℂ} (h : z≠0) :
    advance (fun _ => z) 0 :=
  ⟨fun _ => Complex.log z,continuous_const,fun _ => Complex.exp_log h,sub_self _⟩

theorem adv_scale {m : ℂ} (h : m≠0) {f : I → ℂ} {d : ℂ} :
    advance f d ↔ advance (fun t => m*f t) d :=
  adv_relate (k:=fun _ => Complex.log m) continuous_const
    (fun t => by rw [Complex.exp_log h]) rfl

theorem adv_slit {f : I → ℂ} (c : Continuous f) (l : ∀ t, f t∈Complex.slitPlane) :
    advance f (Complex.log (f 1)-Complex.log (f 0)) :=
  ⟨_,c.clog l,fun t => Complex.exp_log (Complex.slitPlane_ne_zero (l t)),rfl⟩

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
