import SeamCorner
import MeshBase

/-! One formula for both the whole solution space and a specified
fiber. In the whole space y=0 is the target base point of the
contraction. With the base fixed y is the given projection. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

def support (G : Graph) (d : Bool) (z : W) (p : Space) :=
  ∀ i, width (formula G d z) ≤ i → p i=0
def space (G : Graph) (d : Bool) (w : W) := cube (formula G d (board w))
def sector (G : Graph) (d : Bool) (w : W) (b : Bool) (y : Space) :=
  {p | p∈space G d w ∧ (b=true → proj (board w) p=y)}
abbrev Piece (G : Graph) (d : Bool) (w : W) (b : Bool) (y : Space) :=
  ↥(sector G d w b y)
def admissible (w : W) (b : Bool) (y : Space) :=
  y∈cube (Elevator.Middle.expand (board w)) ∧ (b=true ∨ y=0)

theorem corner_data (G : Graph) (d : Bool) (z : W) (p : Space) :
    p∈cube (formula G d z) ↔ Chambers.Geo.unit p ∧ support G d z p ∧
      Flags.oldOK true z p ∧ Flags.allowed G z p ∧ join d (readout G z p) := by
  constructor
  · intro h
    have f (a) (c : corner p a) := (logic _ _ _ _).mp (h.2 _ c).2
    have k (a) (c : corner p a) := (Flags.logic _ _ _ _).mp (f a c).1
    have v := Flags.to_real h.1 (G:=G) (z:=z) (fun a c => (k a c).2)
    exact ⟨h.1,Chambers.Geo.finite_support h,fun a c => (k a c).1,v,
      corner_join v (fun a c => (f a c).2)⟩
  rintro ⟨u,t,f,h,k⟩
  exact ⟨u,fun a c => ⟨fun i b => (c _).1 (t _ b),
    (logic _ _ _ _).mpr ⟨(Flags.logic _ _ _ _).mpr ⟨f a c,Flags.to_bool h c⟩,
      corner_controls h k c⟩⟩⟩

theorem base_ok (h : p∈cube (formula G d z)) : proj z p∈cube (Elevator.Middle.expand z) := by
  have s := ((corner_data _ _ _ _).mp h).2.2.1
  refine ⟨fun i => ?_,fun a c => ?_⟩
  · rw [proj];split
    · exact h.1 _
    exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨v,t,rfl⟩ := Spot.base_point p z a c
  exact Chambers.full ((Flags.original _ _ _).mp (s _ t)).2.1.2

variable {b : Bool}
theorem chosen (k : admissible w b y) (t : p∈sector G d w b y) :
    valid G d y (readout G (board w) p) := by
  obtain ⟨u,_,a,h,j⟩ := (corner_data _ _ _ _).mp t.1
  refine ⟨h.2,u _,u _,j,?_⟩
  rw [toggle]
  exact (Flags.chosen a).2.imp_right fun r => k.2.elim (fun e => (t.2 e).symm.trans r) id

theorem clean (u : p∈sector G d w b y) : Flags.clear p∈sector G d w b y := by
  let z := board w
  obtain ⟨t,m,v,f,a⟩ := (corner_data _ _ _ _).mp u.1
  have h := Flags.chosen v
  have g := Flags.clear_image w p
  have k : readout G z (Flags.clear p)=readout G z p := by
    have e := (far G z).1
    rw [readout,readout,Flags.fields_same,Flags.off _ e.ne',
      Flags.off _ (by unfold endAt;omega : endAt G z≠3)]
  refine ⟨(corner_data _ _ _ _).mpr ⟨fun i => ?_,fun i l => ?_,
    Flags.follows w ?_ ?_ (g.symm ▸ base_ok u.1) (Flags.cleared p),
    ⟨?_,?_⟩,k.symm ▸ a⟩,fun l => g.trans (u.2 l)⟩
  · by_cases e : i=3
    · subst i;rw [Flags.cleared];exact ⟨le_rfl,zero_le_one⟩
    rw [Flags.off _ e];exact t i
  · by_cases e : i=3
    · subst i;exact Flags.cleared _
    rw [Flags.off _ e];exact m _ l
  · rw [Flags.pins,Flags.off _ (by decide : 1≠3),Flags.off _ (by decide : 0≠3),
      Flags.off _ (by decide : 2≠3)]
    exact h.1
  · rw [Flags.closed,g,Flags.off _ (by decide : 2≠3)];exact h.2
  · rw [Flags.off _ (Flags.far _ _ _)];exact f.1
  rw [Flags.fields_same];exact f.2

end
end KnotRoundTrip.Next.Seam
