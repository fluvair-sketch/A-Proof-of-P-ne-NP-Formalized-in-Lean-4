import SlotArcs
import ScreenWinding

/-! An actual obstruction to a deformation. Join two paths with
the same endpoints by traversing the second backwards. Its log
increment is the increment of the pointwise ratio. A deformation
need not fix either pole and need not be the chosen fold. -/
namespace KnotRoundTrip.Next.SlotSpace
open Spot.Ordered.Screen (arc arc_c advance angular)
open unitInterval
open scoped Real Classical
noncomputable section
open Spot.Ordered.Screen (rotation slit adv_scale adv_slit adv_fixed adv_unique)

def increment (p q : I → ℂ) (n : ℤ) :=
  advance (fun t => p t/q t) (angular (2*n))
def turn (S : Set ℂ) :=
  ∃ p q : I → ℂ, Continuous p ∧ Continuous q ∧ (∀ t, p t∈S) ∧ (∀ t, q t∈S) ∧
    p 0=q 0 ∧ p 1=q 1 ∧ increment p q 1
def sweep (S T : Set ℂ) :=
  ∃ H : I × ℂ → ℂ, ContinuousOn H (Set.univ ×ˢ S) ∧
    ∀ p∈S, H (0,p)=p ∧ H (1,p)∈T ∧ ∀ s, H (s,p)∈S

theorem pair_adv {p q : I → ℂ} {a b : ℂ} (h : advance p a) (k : advance q b) :
    advance (fun t => p t/q t) (a-b) := by
  obtain ⟨u,c,e,rfl⟩ := h
  obtain ⟨v,d,g,rfl⟩ := k
  refine ⟨fun t => u t-v t,c.sub d,fun t => ?_,?_⟩
  · rw [Complex.exp_sub,e,g]
  dsimp only;ring

theorem significant : angular (2*1)≠0 := by
  intro v
  have z : angular 0=0 := by simp [angular]
  exact (by decide : (2:ℤ)*1≠0)
    (Spot.Ordered.Screen.angular_inj (v.trans z.symm))

theorem unit_turn : turn oval := by
  refine ⟨arc true,arc false,arc_c _,arc_c _,fun t => .inl ⟨_,rfl⟩,fun t => .inr ⟨_,rfl⟩,
    (endpoints _).1.trans (endpoints _).1.symm,
    (endpoints _).2.trans (endpoints _).2.symm,?_⟩
  have d := pair_adv (Spot.Ordered.Screen.half true) (Spot.Ordered.Screen.half false)
  have a : angular (2*1)=angular (B2.step true)-angular (B2.step false) := by
    simp [angular,B2.step];ring
  rw [increment,a];exact d

theorem upper_log {p : I → ℂ} (v : Continuous p) (b : ∀ t, p t∈upper) :
    advance p (Complex.log (rotation true*p 1)-Complex.log (rotation true*p 0)) := by
  have a : rotation true≠0 := by simp [rotation,Complex.I_ne_zero]
  apply (adv_scale a).mpr
  apply adv_slit (continuous_const.mul v)
  intro t
  obtain ⟨x,h⟩ := b t
  change rotation true*p t∈Complex.slitPlane
  rw [←h];exact slit _ _

theorem no_turn : ¬turn upper := by
  rintro ⟨p,q,a,b,h,k,l,r,u⟩
  have v := pair_adv (upper_log a h) (upper_log b k)
  rw [l,r,sub_self] at v
  exact significant (adv_unique u v)

theorem passes {S T : Set ℂ} (n : ∀ p∈S, p≠0) (m : sweep S T) (x : turn S) : turn T := by
  obtain ⟨H,c,v⟩ := m
  obtain ⟨p,q,a,b,h,k,l,r,u⟩ := x
  let L := fun z : I×I => H (z.1,p z.2)
  let R := fun z : I×I => H (z.1,q z.2)
  have lc : Continuous L := c.comp_continuous
    (continuous_fst.prodMk (a.comp continuous_snd)) (fun z => ⟨Set.mem_univ _,h _⟩)
  have rc : Continuous R := c.comp_continuous
    (continuous_fst.prodMk (b.comp continuous_snd)) (fun z => ⟨Set.mem_univ _,k _⟩)
  have lm (z) : L z≠0 := n _ ((v _ (h z.2)).2.2 _)
  have rm (z) : R z≠0 := n _ ((v _ (k z.2)).2.2 _)
  refine ⟨fun t => L (1,t),fun t => R (1,t),lc.comp (continuous_const.prodMk continuous_id),
    rc.comp (continuous_const.prodMk continuous_id),fun t => (v _ (h t)).2.1,
    fun t => (v _ (k t)).2.1,by simp [L,R,l],by simp [L,R,r],?_⟩
  have e (s) : L (s,0)/R (s,0)=1 := by
    have j : L (s,0)=R (s,0) := by simp [L,R,l]
    rw [j,div_self (rm _)]
  have f (s) : L (s,1)/R (s,1)=1 := by
    have j : L (s,1)=R (s,1) := by simp [L,R,r]
    rw [j,div_self (rm _)]
  have base : (fun t => L (0,t)/R (0,t))=(fun t => p t/q t) := by
    funext t;exact congrArg₂ (·/·) (v _ (h t)).1 (v _ (k t)).1
  exact adv_fixed (fun z => L z/R z) (lc.div rc rm) (fun z => div_ne_zero (lm z) (rm z))
    (fun s => (e s).trans (e 0).symm) (fun s => (f s).trans (f 0).symm)
    (by rw [base];exact u)

theorem impossible : ¬sweep oval upper :=
  fun t => no_turn (passes (fun _ => excludes) t unit_turn)

theorem diagonal (S) : sweep S S :=
  ⟨Prod.snd,continuous_snd.continuousOn,fun _ h => ⟨rfl,h,fun _ => h⟩⟩

end
end KnotRoundTrip.Next.SlotSpace
