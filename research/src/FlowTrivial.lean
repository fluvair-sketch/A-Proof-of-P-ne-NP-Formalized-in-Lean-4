import Simultaneous

/-! Turn the pointwise slides into a single strong deformation
retraction, fixing the projection and fixing the complete section,
for the whole of the expanded space. -/
namespace KnotRoundTrip.Next.Spot.Flow
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers.Geo (Space cube)
open scoped Classical
noncomputable section
variable {s : Bool} {z : W} {φ : CNF} {F : Map}

theorem keep_base (z : W) (k : ℕ) (x : Space) :
    clip z k (reset z x)=reset z x := by
  funext i
  rw [clip]
  split
  · rfl
  next h =>
    have t : ¬window z i := fun e => h (.inr e)
    dsimp only [reset,Function.comp_apply]
    by_cases l : i<cut z
    · rw [put,ite_eq_left l]
    have v : ¬i-cut z<n z := by unfold window at t;omega
    rw [put,ite_eq_right l,proj,ite_eq_right v]

theorem cont_clip (z : W) (k : ℕ) : Continuous (clip z k) := by
  apply continuous_pi
  intro i
  by_cases h : keep z k i
  · simp only [clip,ite_eq_left h];exact continuous_apply _
  simp only [clip,ite_eq_right h];exact continuous_const

theorem fixed_step (z : W) (k : ℕ) (x : Space) (i : ℕ) (h : i≠k) :
    clip z k x i=clip z (k+1) x i := by
  have e : keep z k i ↔ keep z (k+1) i :=
    or_congr (show i<k ↔ i<k+1 by omega) Iff.rfl
  by_cases m : keep z k i
  · rw [clip,clip,ite_eq_left m,ite_eq_left (e.mp m)]
  rw [clip,clip,ite_eq_right m,ite_eq_right (mt e.mpr m)]

theorem sequence (u : Stage z (cube φ) F)
    (h : ∀ p∈cube φ, F p∈fiber s z (proj z p))
    (k : ∀ p∈cube φ, ∀ j, clip z j (F p)∈cube φ) :
    moves z (cube φ) (reset z) F := by
  let f := fun j => clip z j ∘ F
  have ok (j) : Stage z (cube φ) (f j) := by
    refine ⟨(cont_clip z j).comp u.cont,fun x m => ⟨k _ m _,?_,?_⟩⟩
    · funext i
      by_cases v : i<n z
      · have y : keep z j (i+cut z) := .inr ⟨by omega,by omega⟩
        have a := congrFun (u.acts _ m).2.1 i
        simp only [f,proj,clip,Function.comp_apply,ite_eq_left v,ite_eq_left y] at *
        exact a
      simp only [proj,ite_eq_right v]
    intro e
    have t := (u.acts _ m).2.2 e
    exact (congrArg (clip z j) (t.trans e)).trans ((keep_base _ _ _).trans e.symm)
  have r (j) : moves z (cube φ) (f 0) (f j) := by
    induction j with
    | zero => exact stutter (ok _)
    | succ i ih =>
      exact trans ih (one (ok i) (ok (i+1)) (j:=i) (fun x _ => fixed_step z i (F x)))
  exact congr (r (Chambers.width (form s z))) (fun x m => beginning (h x m))
    (fun x m => end_at (h x m))

theorem easy (s : Bool) (absent : ¬on z) : contracts z (cube (form s z)) := by
  have h (p) (t : p∈cube (form s z)) : p∈fiber s z (proj z p) := ⟨t,rfl⟩
  have u (p) (t : p∈cube (form s z)) : p 2=0 :=
    (discrete t).resolve_right (fun y => absent (only (h p t) y).2)
  exact sequence (identity _ _) h (fun p t k => (clips (h p t) (u _ t) k).1)

theorem off_stage (z : W) : Stage z (cube (plain z)) off := by
  constructor
  · refine continuous_pi fun i => ?_
    by_cases h : i=2
    · subst i;simp only [off_switch];exact continuous_const
    simp only [not_switch _ h];exact continuous_apply _
  intro p t
  have m := muted (show p∈flat z (proj z p) from ⟨t,rfl⟩)
  refine ⟨m.1,m.2,?_⟩
  intro e
  have zero : p 2=0 := (congrFun e 2).trans (section_off z (proj z p))
  funext i
  by_cases v : i=2
  · subst i;rw [off_switch,zero]
  exact not_switch _ v

theorem simple (z : W) : contracts z (cube (plain z)) := by
  have h (p : Space) (t : p∈cube (plain z)) : p∈flat z (proj z p) := ⟨t,rfl⟩
  have v (p) (t : p∈cube (plain z)) : off p∈fiber false z (proj z p) :=
    (below false (off_switch p)).mp (muted (h p t))
  exact trans (sequence (off_stage z) v (fun p t k => (flat_clips (h p t) k).1))
    (one (off_stage z) (identity _ _) (j:=2) (fun p _ i r => not_switch p r))

end
end KnotRoundTrip.Next.Spot.Flow
