import FlowTrivial

/-! Trivialization of the *same object* now has a precise meaning:
a strong deformation retraction onto its explicit section, continuous
in time and the starting point, preserving the projection at all times.
The criterion is for all public middle inputs, including NO instances. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers.Geo (Space cube)
open scoped Classical
noncomputable section
variable {d : Bool} {z : W}

def sectionPoint (d : Bool) (z : W) (y : Space) := motion d (put z y)
def shrinks (d : Bool) (z : W) :=
  let S := cube (print d z)
  ∃ H : ℝ × S → Space, Continuous H ∧ ∀ p : S,
    H (0,p)=sectionPoint d z (proj z p) ∧ H (1,p)=p.val ∧
    ∀ t∈Set.Icc (0:ℝ) 1, H (t,p)∈S ∧ proj z (H (t,p))=proj z p ∧
      (p.val=sectionPoint d z (proj z p) → H (t,p)=p.val)

theorem lift (h : Flow.contracts z (cube (old d z))) : shrinks d z := by
  obtain ⟨F,f,v⟩ := h
  let S := cube (print d z)
  let T := cube (old d z)
  let j : S → T := fun p => ⟨motion d p,(equivalent d z _).mp (by rw [reverse _ _];exact p.2)⟩
  have jc : Continuous j := ((continuous d).comp continuous_subtype_val).subtype_mk _
  have chart (p : S) : proj z (j p)=proj z p := unchanged _ _ _
  let H := fun x : ℝ × S => motion d (F (x.1,j x.2))
  refine ⟨H,(continuous d).comp (f.comp (continuous_fst.prodMk (jc.comp continuous_snd))),?_⟩
  intro p
  obtain ⟨a,b,c⟩ := v (j p)
  refine ⟨?_,?_,?_⟩
  · change motion d (F (0,j p))=_
    rw [a,Flow.reset,Function.comp_apply,chart];rfl
  · change motion d (F (1,j p))=_
    rw [b];exact reverse _ _
  intro t u
  obtain ⟨l,r,m⟩ := c t u
  change motion d (F (t,j p))∈_ ∧ proj z (motion d (F (t,j p)))=_ ∧
    (_ → motion d (F (t,j p))=_)
  refine ⟨(equivalent _ _ _).mpr l,(unchanged _ _ _).trans (r.trans (chart _)),?_⟩
  intro e
  have q : (j p).val=Flow.reset z (j p) := by
    rw [Flow.reset,Function.comp_apply,chart]
    exact (congrArg (motion d) e).trans (reverse d _)
  rw [m q];exact reverse d _

theorem section_in (d : Bool) {y : Space} (p : y∈cube (Elevator.Middle.expand z)) :
    sectionPoint d z y∈after d z y := by
  rw [←(carried _ _ _).1]
  have h : put z y∈before d z y := by
    cases d
    · exact home true p
    exact (below true (section_off _ _)).mpr (home true p)
  exact ⟨_,h,rfl⟩

theorem on_fiber (h : shrinks d z) {y : Space} (v : y∈cube (Elevator.Middle.expand z)) :
    IsPathConnected (after d z y) := by
  obtain ⟨H,c,u⟩ := h
  refine ⟨_,section_in d v,?_⟩
  intro x p
  let a : cube (print d z) := ⟨x,p.1⟩
  obtain ⟨l,r,e⟩ := u a
  have eq : proj z a=y := p.2
  rw [eq] at l
  let path : _root_.Path (sectionPoint d z y) x :=
    { toFun := fun t => H (t.val,a)
      continuous_toFun := c.comp (continuous_subtype_val.prodMk continuous_const)
      source' := l
      target' := r }
  exact ⟨path,fun t => ⟨(e _ t.property).1,((e _ t.property).2.1).trans eq⟩⟩

theorem deformation (z : W) :
    (shrinks false z ↔ ¬on z) ∧ shrinks true z := by
  refine ⟨⟨?_,fun n => lift (d:=false) (Flow.easy true n)⟩,lift (d:=true) (Flow.simple _)⟩
  intro h a
  have v : (0:Space)∈cube (Elevator.Middle.expand z) :=
    bottom ▸ Chambers.Geo.include_vertex a.2
  exact ((classification v).1.mpr ⟨rfl,a⟩) (on_fiber h v).isConnected

def obstruction : Language := {z | ¬shrinks false z}
theorem complete_problem :
    obstruction=problem true ∧ NPComplete obstruction ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ obstruction∉P) := by
  have eq : obstruction=problem true := by
    ext z
    exact (not_congr (deformation z).1).trans (not_not.trans (unique _ _).symm)
  rw [eq]
  exact ⟨rfl,problem_complete _,(criterion _).1⟩

end
end KnotRoundTrip.Next.Spot.Ordered
