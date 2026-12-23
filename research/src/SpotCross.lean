import SpotSquare
import Mathlib.Tactic.Linarith

/-! Actual opposite half twists inside one and the same real fiber.
Height is an explicitly chosen extra coordinate. Time is the braid
parameter. Each block has the same incoming and outgoing unordered
pair, so blocks may be stacked in any order. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT
open Elevator.Middle
open Chambers.Geo (Space)
open unitInterval
open scoped Classical
noncomputable section

def height (b : Bool) (t : I) : ℝ :=
  if b then 1/2+(t:ℝ)*(1-(t:ℝ)) else 1/2-(t:ℝ)*(1-(t:ℝ))
def first (b : Bool) (t : I) : ℝ × ℝ := ((t:ℝ),height b t)
def second (b : Bool) (t : I) : ℝ × ℝ := (1-(t:ℝ),height (!b) t)

theorem within (b : Bool) (t : I) : height b t∈Set.Icc (0:ℝ) 1 := by
  have l := mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
  have r := sq_nonneg ((t:ℝ)-1/2)
  rw [height];split <;> constructor <;> nlinarith

theorem height_c (b : Bool) : Continuous (height b) := by
  have u : Continuous (fun t : I => (t:ℝ)*(1-(t:ℝ))) :=
    continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)
  cases b
  · exact continuous_const.sub u
  exact continuous_const.add u

theorem transverse (t : I) : (t:ℝ)=1-(t:ℝ) ↔ (t:ℝ)=1/2 :=
  ⟨fun h => by linarith,fun h => by linarith⟩

theorem separation (b : Bool) (t : I) (cross : (t:ℝ)=1/2) :
    height b t≠height (!b) t ∧ (height b t > height (!b) t ↔ b=true) := by
  cases b <;> norm_num [height,cross]

structure Half (z : W) (b : Bool) (l r : Space) (p q : Strand) : Prop where
  path : Continuous p ∧ Continuous q
  valid : ∀ t, p t∈flat z 0 ∧ q t∈flat z 0
  source : p 0=l ∧ q 0=r
  target : p 1=r ∧ q 1=l
  disjoint : ∀ t, p t≠q t
  crossing : ∀ t, p t 2=q t 2 ↔ (t:ℝ)=1/2
  side : ∀ t, p t 2=q t 2 → (p t (spare z)>q t (spare z) ↔ b=true)
  screen : ∀ t, view (spare z) (p t)=first b t ∧ view (spare z) (q t)=second b t

theorem half {z : W} {a : TotalAssignment} (w : square z a) (b : Bool) :
    Half z b (tile z a (0,1/2)) (tile z a (1,1/2))
      (tile z a ∘ first b) (tile z a ∘ second b) := by
  have f : Continuous (first b) := continuous_subtype_val.prodMk (height_c b)
  have g : Continuous (second b) :=
    (continuous_const.sub continuous_subtype_val).prodMk (height_c (!b))
  have h (t : I) : (tile z a ∘ first b) t 2=(tile z a ∘ second b) t 2 ↔ (t:ℝ)=1/2 := by
    simp only [Function.comp_apply,tile,ite_true,first,second];exact transverse t
  refine ⟨⟨(continuous_tile z a).comp f,(continuous_tile z a).comp g⟩,?_,?_,?_,?_,h,?_,
    fun _ => ⟨screen _ _ _,screen _ _ _⟩⟩
  · intro t
    have v : 1-(t:ℝ)∈Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩
    exact ⟨w _ t.property (within b t),w _ v (within (!b) t)⟩
  · simp [first,second,height]
  · simp [first,second,height]
  · intro t e
    have u := congrArg (view (spare z)) e
    simp only [Function.comp_apply,screen] at u
    exact (separation b t ((h t).mp (congrFun e 2))).1 (congrArg Prod.snd u)
  intro t v
  simp only [Function.comp_apply,tile,(space z).1.ne',ite_false,ite_true,first,second]
  exact (separation b t ((h t).mp v)).2

theorem directions {z : W} (p : on z) :
    ∃ l r : Space, l 2=0 ∧ r 2=1 ∧ ∀ b, ∃ a c, Half z b l r a c := by
  obtain ⟨a,v,_,_⟩ := surface p
  exact ⟨_,_,by rw [tile,ite_eq_left rfl],by rw [tile,ite_eq_left rfl],fun b => ⟨_,_,half v b⟩⟩

end
end KnotRoundTrip.Next.Spot
