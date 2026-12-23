import DuoInput

/-! The actual six edges carry the continuous angle obstruction.
Project an already checked loop onto its first three moving
coordinates, with all unused coordinates set to zero. -/
namespace KnotRoundTrip.Next.Shore.Duo
open Complexity Complexity.SAT BarrierRoundTrip
open Chambers.Geo (Space cube unit corner line along)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {d e : Bool} {a : TotalAssignment} {s z : Bits} {p q : Space}

open Overall.Fold (localAt)
open Flags (corner_of co)
open Spot.Ordered.Screen (advance angular)
def trim (p : Space) : Space := fun i => if i<3 then p i else 0
theorem trim_c : Continuous trim := by
  apply continuous_pi
  intro i
  by_cases h : i<3
  · simp only [trim,ite_eq_left h];exact continuous_apply _
  simp only [trim,ite_eq_right h];exact continuous_const

theorem cast (h : p∈cube (Overall.Expand.form true z)) :
    trim (localAt z p)∈cube (form true) := by
  refine ⟨fun i => ?_,fun a t => ⟨fun j s => ?_,?_⟩⟩
  · unfold trim;split
    · exact h.1 _
    exact ⟨le_rfl,zero_le_one⟩
  · apply (t j).1
    change 41≤j at s
    exact ite_eq_right (by omega)
  have ok := Overall.Fold.phase h
  apply (truth _ _).mpr
  apply Square.evaluation _ t
  simpa only [trim,ite_eq_left (by decide : 2<3),ite_eq_left (by decide : 1<3),
    ite_eq_left (by decide : 0<3)] using ok

theorem permits (h : p∈cube (form true)) : Square.permitted true (p 2) (p 1) (p 0) := by
  have k (r) : Square.rule true (co p r 0) (co p r 1) (co p r 2) :=
    (truth _ _).mp (h.2 _ (corner_of p r)).2
  constructor
  · intro x y
    have z := (k (fun i => i=0)).1 (by simp [co,x]) (by simp [co,y])
    simpa [co] using z
  intro x y
  have z := (k (fun i => i≠0)).2 (by simp [co,x]) (by simp [co,y])
  simpa [co] using z
theorem avoids (h : p∈cube (form true)) : Square.ray p≠0 := by
  have a : Square.border p := by
    have k := permits h
    by_contra! n
    unfold Square.border at n
    push Not at n
    exact zero_ne_one ((k.1 n.2.2.2 n.2.1).symm.trans (k.2 n.2.2.1 n.1))
  rw [Square.ray,Ne,Complex.ext_iff,Spot.Ordered.Screen.xy_re,Spot.Ordered.Screen.xy_im,
    Complex.zero_re,Complex.zero_im]
  intro e
  rcases a with l|l|l|l <;> linarith

theorem loop : ∃ f : I → Space, Continuous f ∧ (∀ t, f t∈cube (form true)) ∧
    f 0=f 1 ∧ advance (fun t => Square.ray (f t)) (angular 2) := by
  let x := Overall.source []
  let z := Overall.compress x
  have b : Spot.on z := by rw [show z = Overall.fixed [] from Overall.hit _];exact (Overall.clear _).mpr Coast.fresh
  have w := (Overall.Fold.located x (Overall.Fold.target z)).mpr
    ⟨(Overall.Fold.start x).mpr b,rfl⟩
  obtain ⟨f,c,g,u,l⟩ := w
  refine ⟨fun t => trim (localAt z (f t)),trim_c.comp ((Overall.Fold.c_local z).comp c),
    fun t => cast (g t).1,congrArg (trim ∘ localAt z) u,?_⟩
  have same (p) : Square.ray (trim p)=Square.ray p := rfl
  simp only [same];exact l

theorem essential : ¬ContractibleSpace ↥(cube (form true)) := by
  intro j
  obtain ⟨f,c,p,k,t⟩ := loop
  obtain ⟨a,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp j
  let v : I → ↥(cube (form true)) := fun r => ⟨f r,p r⟩
  have w : Continuous v := c.subtype_mk _
  let L : I×I → ℂ := fun r => Square.ray (H (r.1,v r.2)).val
  have m : Continuous L := Square.ray_c.comp
    (continuous_subtype_val.comp (H.continuous.comp (continuous_fst.prodMk (w.comp continuous_snd))))
  refine Overall.Cap.free_base L m (fun r => avoids (H _).2) ?_ ?_ ?_
  · intro r
    have e : v 0=v 1 := Subtype.ext k
    change Square.ray (H (r,v 0)).val=Square.ray (H (r,v 1)).val
    rw [e]
  · have e : (fun t => L (0,t))=(fun t => Square.ray (f t)) := by
      funext t
      exact congrArg (fun p : ↥(cube (form true)) => Square.ray p.val) (H.map_zero_left (v t))
    rwa [e]
  intro r
  have eq (i : I) : L (1,i)=Square.ray a.val :=
    congrArg (fun p : ↥(cube (form true)) => Square.ray p.val) (H.map_one_left (v i))
  exact (eq r).trans (eq _).symm

end
end KnotRoundTrip.Next.Shore.Duo
