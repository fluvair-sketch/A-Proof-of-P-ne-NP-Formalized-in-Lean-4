import ScreenTurn

/-! A two-dimensional antipodal obstruction from the same logarithm
argument. If the square interpolates a path and the negative of its
reverse, with the endpoints fixed, it must hit zero. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open unitInterval
open scoped Real Topology
noncomputable section

def hasLift (f : I → ℂ) := ∃ d, advance f d

theorem nearby_lift {f g : I → ℂ} {k : I → ℂ} (c : Continuous k)
    (a : ∀ t, Complex.exp (k t)*f t=g t) : hasLift f ↔ hasLift g := by
  constructor
  · rintro ⟨_,u,h,v,_⟩
    refine ⟨_,fun t => k t+u t,c.add h,fun t => ?_,rfl⟩
    rw [Complex.exp_add,v,a]
  rintro ⟨_,u,h,v,_⟩
  refine ⟨_,fun t => u t-k t,h.sub c,fun t => ?_,rfl⟩
  rw [Complex.exp_sub,v,←a,mul_comm,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

theorem path_lift {f : I → ℂ} (h : Continuous f) (v : ∀ t, f t≠0) : hasLift f := by
  let F := fun x : I×I => f (x.1*x.2)
  have c : Continuous F := h.comp (continuous_fst.mul continuous_snd)
  have n (p) : F p≠0 := v _
  let A := {s : I | hasLift (fun t => F (s,t))}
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
      p (show (r,t)∈U ×ˢ V from ⟨e,m (Set.mem_univ _)⟩)
    refine nearby_lift (k:=fun t => Complex.log (R (r,t)))
      ((cr.comp (continuous_const.prodMk continuous_id)).clog ok) ?_
    intro t
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (ok _))]
    exact div_mul_cancel₀ _ (n _)
  have cl : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_forall_mem_open.mpr fun s u => ?_
      obtain ⟨V,c,v,w⟩ := near s
      exact ⟨V,fun r e x => u ((w r e).mpr x),c,v⟩
    refine isOpen_iff_forall_mem_open.mpr fun s u => ?_
    obtain ⟨V,c,v,w⟩ := near s
    exact ⟨V,fun r e => (w r e).mp u,c,v⟩
  have z : (0:I)∈A := by
    change hasLift (fun t : I => f (0*t))
    simp only [zero_mul];exact ⟨_,adv_const (v _)⟩
  have o : (1:I)∈A := by rw [cl.eq_univ ⟨0,z⟩];trivial
  change hasLift (fun t : I => f (1*t)) at o
  simpa only [one_mul] using o

theorem rev_adv {f : I → ℂ} {d : ℂ} (h : advance f d) :
    advance (fun t => -f (unitInterval.symm t)) (-d) := by
  obtain ⟨u,c,h,e⟩ := h
  apply sign_change (f:=fun t => f (unitInterval.symm t))
  refine ⟨u ∘ unitInterval.symm,c.comp unitInterval.continuous_symm,fun t => h _,?_⟩
  simp only [Function.comp_apply,unitInterval.symm_one,unitInterval.symm_zero,←e,neg_sub]

theorem odd_zero {F : I × I → ℂ} (c : Continuous F)
    (a : ∀ s, F (s,0)=F (0,0)) (b : ∀ s, F (s,1)=F (0,1))
    (r : ∀ t, F (1,t)= -F (0,unitInterval.symm t)) :
    ∃ p, F p=0 := by
  by_contra! n
  obtain ⟨d,h⟩ := path_lift (f:=fun t => F (0,t))
    (c.comp (continuous_const.prodMk continuous_id)) (fun t => n _)
  have q := adv_fixed F c n a b h
  have same : (fun t => F (1,t))=(fun t => -F (0,unitInterval.symm t)) := funext r
  rw [same] at q
  have x := adv_unique q (rev_adv h)
  have k : d=0 := by linear_combination x/2
  obtain ⟨u,_,y,e⟩ := h
  have he : u 1=u 0 := sub_eq_zero.mp (e.trans k)
  have j : F (0,1)=F (0,0) := (y 1).symm.trans ((congrArg Complex.exp he).trans (y 0))
  have z := (a 1).symm.trans (r 0)
  rw [unitInterval.symm_zero,j] at z
  apply n (0,0)
  linear_combination z/2

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
