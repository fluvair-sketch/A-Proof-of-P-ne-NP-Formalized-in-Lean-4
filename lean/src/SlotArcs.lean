import ScreenTurn

/-! A fiberwise suspension of the finite tag map. The two projection
labels are parallel arcs with common poles. This is a construction
on the actual support data, not an embedding of machine tapes.
It uses no over/under convention. -/
namespace KnotRoundTrip.Next.SlotSpace
open Spot.Ordered.Screen (arc arc_c advance angular)
open unitInterval
open scoped Real Classical
noncomputable section

def upper := Set.range (arc true)
def lower := Set.range (arc false)
def oval := upper ∪ lower
def read (p : ℂ) := (1-p.re)/2
def fold (p : ℂ) := Spot.Ordered.Screen.xy p.re |p.im|

theorem endpoints (b : Bool) : arc b 0=1 ∧ arc b 1= -1 := by
  simp [arc,Spot.Ordered.arch,Spot.Ordered.Screen.xy]
theorem recover (b : Bool) (t : I) : read (arc b t)=(t:ℝ) := by
  simp only [read,arc,Spot.Ordered.Screen.xy_re];ring
theorem one_to_one (b : Bool) : Function.Injective (arc b) := by
  intro t u e
  have a := congrArg read e
  rw [recover,recover] at a
  exact Subtype.ext a
theorem folded (b : Bool) (t : I) : fold (arc b t)=arc true t := by
  have h := (Spot.Ordered.arch_bounds true t).1
  cases b <;> simp [fold,arc,show ∀ u, Spot.Ordered.arch false u=0 from fun _ => rfl,
    abs_of_nonneg h]
theorem fold_c : Continuous fold :=
  Spot.Ordered.Screen.xy_c Complex.continuous_re Complex.continuous_im.abs
theorem retract : Continuous fold ∧ Set.MapsTo fold oval upper ∧ ∀ p∈upper, fold p=p := by
  refine ⟨fold_c,?_,?_⟩
  · rintro _ (⟨t,rfl⟩|⟨t,rfl⟩) <;> exact ⟨_,(folded _ t).symm⟩
  rintro _ ⟨t,rfl⟩;exact folded _ _

theorem separated {s t : I} : arc true s=arc false t ↔
    s=t ∧ (t=0 ∨ t=1) := by
  constructor
  · intro e
    have a := congrArg read e
    rw [recover,recover] at a
    have u : s=t := Subtype.ext a
    subst s
    have h := congrArg Complex.im e
    simp only [arc,Spot.Ordered.Screen.xy_im,Spot.Ordered.arch,ite_true,
      Bool.false_eq_true,ite_false,Bool.not_true,Bool.not_false,sub_zero,zero_sub] at h
    have k : 2*(t:ℝ)*(1-(t:ℝ))=0 := by linarith
    simp only [mul_eq_zero,sub_eq_zero,OfNat.ofNat_ne_zero,false_or] at k
    exact ⟨rfl,k.imp (fun x => Subtype.ext x) (fun x => Subtype.ext x.symm)⟩
  rintro ⟨rfl,h|h⟩
  · rw [h,(endpoints _).1,(endpoints _).1]
  rw [h,(endpoints _).2,(endpoints _).2]

theorem arc_nonzero (b : Bool) (t : I) : arc b t≠0 := by
  intro h
  exact Complex.slitPlane_ne_zero (Spot.Ordered.Screen.slit b t) (by rw [h,mul_zero])

theorem excludes {z : ℂ} (q : z∈oval) : z≠0 := by
  rcases q with ⟨t,rfl⟩|⟨t,rfl⟩ <;> exact arc_nonzero _ _

theorem poles : upper ∩ lower={1,(-1:ℂ)} := by
  ext z
  constructor
  · rintro ⟨⟨s,rfl⟩,⟨t,h⟩⟩
    obtain ⟨rfl,e⟩ := separated.mp h.symm
    rcases e with rfl|rfl
    · exact .inl (endpoints true).1
    exact .inr (endpoints true).2
  rintro (rfl|(rfl : z= -1))
  · exact ⟨⟨0,(endpoints _).1⟩,⟨0,(endpoints _).1⟩⟩
  exact ⟨⟨1,(endpoints _).2⟩,⟨1,(endpoints _).2⟩⟩

end
end KnotRoundTrip.Next.SlotSpace
