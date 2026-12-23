import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.PathConnected

/-! Endpoint change of a continuous complex logarithm.
Homotopy invariance follows from the tube lemma on the compact
interval and local uniqueness. The proof needs no axiom about
isotopy, diagram reduction or the identification of B₂ with ℤ. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open unitInterval
open scoped Real Topology
noncomputable section

def advance (f : I → ℂ) (d : ℂ) : Prop :=
  ∃ u : I → ℂ, Continuous u ∧ (∀ t, Complex.exp (u t)=f t) ∧ u 1-u 0=d

theorem adv_unique {f : I → ℂ} {d e : ℂ} (p : advance f d) (q : advance f e) :
    d=e := by
  obtain ⟨u,h,a,rfl⟩ := p
  obtain ⟨v,k,b,rfl⟩ := q
  let g := fun t => (u t-v t)-(u 0-v 0)
  have gc : Continuous g := (h.sub k).sub continuous_const
  have ge (t) : Complex.exp (g t)=1 := by
    have aux (s) : Complex.exp (u s-v s)=1 :=
      Complex.exp_eq_exp_iff_exp_sub_eq_one.mp ((a s).trans (b s).symm)
    rw [show g t=_ from rfl,Complex.exp_sub,aux,aux,div_one]
  let A := {x : I | g x=0}
  have cl : IsClosed A := isClosed_eq gc continuous_const
  have op : IsOpen A := by
    have m : A=(fun t => (g t).im) ⁻¹' Set.Ioo (-π) π := by
      ext t
      change g t=0 ↔ -π < (g t).im ∧ (g t).im < π
      refine ⟨fun y => by simp [y,Real.pi_pos],fun y => ?_⟩
      rw [←Complex.log_exp y.1 y.2.le,ge,Complex.log_one]
    rw [m]
    exact isOpen_Ioo.preimage (Complex.continuous_im.comp gc)
  have full := IsClopen.eq_univ (s:=A) ⟨cl,op⟩ ⟨0,sub_self _⟩
  have eq : g 1=0 := show (1:I)∈A by rw [full];trivial
  unfold g at eq
  linear_combination eq

variable {f g : I → ℂ} {d : ℂ}

theorem adv_relate {k : I → ℂ} (c : Continuous k)
    (a : ∀ t, Complex.exp (k t)*f t=g t) (z : k 0=k 1) :
    advance f d ↔ advance g d := by
  constructor
  · rintro ⟨u,h,v,e⟩
    refine ⟨fun t => k t+u t,c.add h,fun t => ?_,?_⟩
    · rw [Complex.exp_add,v,a]
    dsimp only
    rw [z,add_sub_add_left_eq_sub,e]
  rintro ⟨u,h,v,e⟩
  refine ⟨fun t => u t-k t,h.sub c,fun t => ?_,?_⟩
  · rw [Complex.exp_sub,v,←a, mul_comm,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  dsimp only
  rw [z,sub_sub_sub_cancel_right,e]

theorem adv_fixed (F : I × I → ℂ) (c : Continuous F) (n : ∀ p, F p≠0)
    (a : ∀ s, F (s,0)=F (0,0)) (b : ∀ s, F (s,1)=F (0,1))
    (h : advance (fun t => F (0,t)) d) :
    advance (fun t => F (1,t)) d := by
  let A := {s : I | advance (fun t => F (s,t)) d}
  have near (s : I) : ∃ U : Set I, IsOpen U ∧ s∈U ∧ ∀ r∈U, (s∈A ↔ r∈A) := by
    let R := fun x : I×I => F x / F (s,x.2)
    have cr : Continuous R :=
      c.div (c.comp (continuous_const.prodMk continuous_snd)) (fun _ => n _)
    have sub : ({s} : Set I) ×ˢ (Set.univ : Set I) ⊆ R ⁻¹' Complex.slitPlane := by
      rintro ⟨i,t⟩ ⟨(k : i=s),_⟩;subst i
      change F (s,t)/F (s,t)∈Complex.slitPlane
      rw [div_self (n _)];exact Complex.one_mem_slitPlane
    obtain ⟨U,V,o,_,l,m,p⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ (Complex.isOpen_slitPlane.preimage cr) sub
    refine ⟨U,o,l rfl,fun r e => ?_⟩
    have ok (t : I) : R (r,t)∈Complex.slitPlane :=
      p (show (r,t)∈U ×ˢ V from ⟨e,m trivial⟩)
    refine adv_relate (k:=fun t => Complex.log (R (r,t)))
      ((cr.comp (continuous_const.prodMk continuous_id)).clog ok) ?_ ?_
    · intro t
      rw [Complex.exp_log (Complex.slitPlane_ne_zero (ok _))]
      exact div_mul_cancel₀ _ (n _)
    change Complex.log (F (r,0)/F (s,0))=Complex.log (F (r,1)/F (s,1))
    rw [a r,a s,b r,b s,div_self (n _),div_self (n _)]
  have cl : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_forall_mem_open.mpr fun s u => ?_
      obtain ⟨V,c,v,w⟩ := near s
      exact ⟨V,fun r e x => u ((w r e).mpr x),c,v⟩
    refine isOpen_iff_forall_mem_open.mpr fun s u => ?_
    obtain ⟨V,c,v,w⟩ := near s
    exact ⟨V,fun r e => (w r e).mp u,c,v⟩
  exact show (1:I)∈A by rw [cl.eq_univ ⟨0,h⟩];trivial

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
