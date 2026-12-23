import Complexitylib.Models.TuringMachine
import Mathlib.Algebra.Group.Basic

/-! Arbitrary group transport on deterministic terminating histories.
These lemmas use neither a uniform bound nor polynomial time.
For each configuration, integrate labels along its unique remaining
run. All closed walks made only of actual transitions and their
reverses then have trivial product. -/
namespace KnotRoundTrip.Next.History
open Complexity
open scoped Classical
noncomputable section

variable {X G : Type*} [Group G]

inductive Forward (step : X → Option X) (label : X → X → G) :
    X → X → G → Prop where
  | stop (x) : Forward step label x x 1
  | step {x y z g} (mv : step x=some y) (tail : Forward step label y z g) :
      Forward step label x z (label x y*g)

variable {step : X → Option X} {label : X → X → G}
    {x y z : X} {g k : G}

def finished (step : X → Option X) (label : X → X → G) (x : X) (g : G) :=
  ∃ y, Forward step label x y g ∧ step y=none

theorem unique (a : Forward step label x y g) (p : step y=none)
    (b : Forward step label x z k) (q : step z=none) : g=k := by
  induction a generalizing z k with
  | stop =>
    cases b with
    | stop => rfl
    | step s _ => rw [p] at s;contradiction
  | step s _ ih =>
    cases b with
    | stop => rw [q] at s;contradiction
    | step r v =>
      cases Option.some.inj (s.symm.trans r)
      rw [ih p v q]

def height (step : X → Option X) (label : X → X → G) (x : X) :=
  if a : ∃ g, finished step label x g then a.choose else 1

theorem determined (a : Forward step label x y g) (p : step y=none) :
    height step label x=g := by
  have h : ∃ k, finished step label x k := ⟨g,y,a,p⟩
  obtain ⟨z,c,t⟩ := h.choose_spec
  rw [height,dite_eq_left h]
  exact unique c t a p

theorem tail_eq (mv : step x=some y) (h : ∃ k, finished step label y k) :
    label x y=height step label x * (height step label y)⁻¹ := by
  obtain ⟨g,z,a,t⟩ := h
  rw [determined (.step mv a) t,determined a t,mul_inv_cancel_right]

inductive Walk (step : X → Option X) (label : X → X → G) :
    X → X → G → Prop where
  | same (x : X) : Walk step label x x 1
  | tick {x y : X} (v : step x=some y) (l : ∃ k, finished step label y k) :
      Walk step label x y (label x y)
  | back {x y : X} {g : G} (p : Walk step label x y g) : Walk step label y x g⁻¹
  | later {x y z : X} {g k : G} (a : Walk step label x y g) (b : Walk step label y z k) :
      Walk step label x z (g*k)

theorem path_value (h : Walk step label x y g) :
    g=height step label x*(height step label y)⁻¹ := by
  induction h with
  | same => simp
  | tick v l => exact tail_eq v l
  | back _ ih => rw [ih,mul_inv_rev,inv_inv]
  | later _ _ u v => rw [u,v,mul_assoc,←mul_assoc (height _ _ _)⁻¹,inv_mul_cancel,one_mul]

theorem closed (h : Walk step label x x g) : g=1 := by rw [path_value h,mul_inv_cancel]

theorem seam (a : Forward step label x y g) (p : step y=none) (target : G) :
    ∃! back : G, g*back=target := by
  have e := determined a p
  refine ⟨(height step label x)⁻¹*target,?_,?_⟩
  · rw [e];exact mul_inv_cancel_left _ _
  intro t q;rw [e,←q,inv_mul_cancel_left]

variable {n : ℕ} (M : TM n)

theorem integral (L : Cfg n M.Q → Cfg n M.Q → G)
    {x y : Cfg n M.Q} {t} (h : M.reachesIn t x y) :
    ∃ g, Forward M.step L x y g := by
  induction h with
  | zero => exact ⟨_,.stop _⟩
  | step mv _ ih =>
    obtain ⟨g,p⟩ := ih;exact ⟨_,.step mv p⟩

theorem terminating (L : Cfg n M.Q → Cfg n M.Q → G)
    {x y : Cfg n M.Q} {t} (h : M.reachesIn t x y) (p : M.halted y) :
    Forward M.step L x y (height M.step L x) ∧
    (∀ g, Walk M.step L x x g → g=1) ∧
    (∀ goal : G, ∃! b, height M.step L x*b=goal) := by
  have a : M.step y=none := by rw [TM.step,ite_eq_left p]
  obtain ⟨g,r⟩ := integral M L h
  rw [determined r a]
  exact ⟨r,fun _ v => closed v,fun v => seam r a v⟩

end
end KnotRoundTrip.Next.History
