import FlagUpper

/-! Remove only coordinate 3. The old guarded formula accepts this
specialization. The new appended variables and all public coordinates
are untouched, even at a point lying in a higher-dimensional face. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}
open TapeCuts (skip)
open Spot (project rest data)
open Spot.Free (board)

variable {q : Space}

def clear (p : Space) := Function.update p 3 0
theorem c_clear : Continuous clear := by
  apply continuous_pi
  intro i
  by_cases e : i=3
  · subst i;simp [clear,continuous_const]
  simp only [clear,Function.update_of_ne e];exact continuous_apply _
theorem cleared (p : Space) : clear p 3=0 := Function.update_self _ _ _
theorem off {i : ℕ} (p : Space) (h : i≠3) : clear p i=p i :=
  Function.update_of_ne h _ _
theorem fixed_clear (h : p 3=0) : clear p=p := by
  rw [clear,←h,Function.update_eq_self]

theorem far (G : Graph) (z : W) (i : ℕ) : wire G z i≠3 := by
  have := (before G z).1
  rw [wire];split <;> omega

theorem fields_same (G : Graph) (z : W) (p : Space) :
    read G z (clear p)=read G z p := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change values _ _ _ _=values _ _ _ _
    rw [values,values,off p (row_index z i).1.ne']
  change slackAt _ _ _ _=slackAt _ _ _ _
  rw [slackAt,slackAt,off p (far _ _ _)]

theorem clear_image (w : W) (p : Space) : proj (board w) (clear p)=proj (board w) p := by
  funext i
  have v : 3<cut (board w) := Spot.Ordered.Screen.larger w
  rw [proj,proj,off _ (by omega : i+cut (board w)≠3)]

theorem clean (t : p∈fiber G d (board w) y) : clear p∈fiber G d (board w) y := by
  obtain ⟨u,h,k,a⟩ := (space _ _ _ _).mp t.1
  have m := chosen k
  have v := clear_image w p
  refine ⟨(space _ _ _ _).mpr ⟨fun i => ?_,fun i e => ?_,
    follows w ?_ ?_ (v.symm ▸ projection t.1) (cleared p),?_,?_⟩,v.trans t.2⟩
  · by_cases e : i=3
    · subst i;rw [cleared];exact ⟨le_rfl,zero_le_one⟩
    rw [off _ e];exact u i
  · by_cases k : i=3
    · subst i;exact cleared _
    rw [off _ k];exact h _ e
  · rw [pins,off _ (by decide : 1≠3),off _ (by decide : 0≠3),off _ (by decide : 2≠3)]
    exact m.1
  · rw [closed,v,off _ (by decide : 2≠3)];exact m.2
  · rw [off _ (far _ _ _)];exact a.1
  rw [fields_same];exact a.2

theorem transition (t : p∈fiber G d (board w) y) (i : I) :
    Chambers.Geo.line p (clear p) i∈fiber G d (board w) y ∧
    Chambers.Geo.line p (clear p) i 2=p 2 := by
  have v := clean t
  obtain ⟨a,b⟩ := Chambers.Geo.along t.1.1 v.1.1 i
  exact ⟨⟨Spot.convex_edge t.1 v.1 (j:=3) (fun _ e => (off p e).symm) b a,
    (between_projection b (clear_image _ _).symm).trans t.2⟩,b _ (off _ (by decide : 2≠3)).symm⟩

end
end KnotRoundTrip.Next.Flags
