import FlagInsert
import FlagHomotopy
import FlagSimplex
import ScreenBox

/-! The insert is an actual section into the old zero fiber. All
other projected solutions lift to the lower layer. -/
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

variable {v : Space×Space}

def legal (d : Bool) (y : Space) (v : Space×Space) :=
  (d=false → v.2 0=0 ∨ v.2 0=1) ∧ (v.2 0=0 ∨ y=0)

theorem zero_base (w : W) : (0:Space)∈cube (Elevator.Middle.expand (board w)) :=
  Spot.bottom ▸ Chambers.Geo.include_vertex (Spot.Free.yes w).2

theorem section_ok_real (h : v∈model G) (t : y∈cube (Elevator.Middle.expand (board w)))
    (a : legal d y v) : insertAt G d (board w) y v∈fiber G d (board w) y := by
  have q := valid h t d
  have s := preserve G d t v
  refine ⟨(space _ _ _ _).mpr ⟨q.1,q.2.1,?_,q.2.2⟩,s⟩
  apply follows w
  · exact ⟨rfl,rfl,a.1⟩
  · rw [closed,s,(front _ _ _ _ _).2.2];exact a.2
  · rwa [s]
  have l := Spot.Ordered.Screen.larger w
  rw [prefix_at _ _ _ _ _ _ (by decide) (before G _).1,Spot.put,ite_eq_left l]

theorem section_low (G : Graph) (d : Bool)
    (t : y∈cube (Elevator.Middle.expand (board w))) :
    insertAt G d (board w) y (base,0)∈fiber G d (board w) y :=
  section_ok_real (base_low G) t ⟨fun _ => .inl rfl,.inl rfl⟩

theorem section_top (h : v∈high G) (w : W) (d : Bool) :
    insertAt G d (board w) 0 v∈top G d (board w) :=
  ⟨section_ok_real h.1 (zero_base w) ⟨fun _ => .inr h.2,.inr rfl⟩,h.2⟩

theorem achieved (G : Graph) (d : Bool) (w : W) (y : Space) :
    (fiber G d (board w) y).Nonempty ↔ y∈cube (Elevator.Middle.expand (board w)) :=
  ⟨fun ⟨_,t,v⟩ => v ▸ projection t,fun h => ⟨_,section_low _ _ h⟩⟩

theorem corners (h : p∈fiber G d z y) :
    read G z p∈model G ∧ legal d y (read G z p) ∧ pins d p := by
  have v := (space _ _ _ _).mp h.1
  have u := chosen v.2.2.1
  have e : (read G z p).2 0=p 2 := zero_wire G z p
  refine ⟨v.2.2.2.2,?_,u.1⟩
  rw [legal,e,←h.2]
  exact ⟨u.1.2.2,u.2⟩

theorem zero_three (h : p∈top G d (board w)) : p 3=0 :=
  upper ((space _ _ _ _).mp h.1.1).2.2.1 (by rw [h.2];norm_num)

end
end KnotRoundTrip.Next.Flags
