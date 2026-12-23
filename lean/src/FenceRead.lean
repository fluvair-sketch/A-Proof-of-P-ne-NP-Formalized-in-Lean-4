import FenceType

/-! The ordinary middle-board language. Its answer can be computed
from the complete pair of public rows. The compiler never makes
this comparison; it writes separate one-bit edge clauses. -/
namespace KnotRoundTrip.Next.Fence
open Flags (Graph)
open Chambers.Geo (Space cube)
open Complexity BarrierRoundTrip
open Stars (W)
open Finset
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {m i j k : ℕ} {u v : Data} {G : Graph}

open Residue (decode)
open Spot.Free (board)
def width (z : W) := ((decode z).length-3)/3+1
def left (z : W) (i : ℕ) := SAT.Assignment.get (decode z) i
def right (z : W) (i : ℕ) := SAT.Assignment.get (decode z) (2*width z+i)
def source (z : W) := graph (width z) (left z) (right z)
def equality (z : W) := same (width z) (left z) (right z)
def grown (d : Bool) (z : W) := Seam.formula (source z) d z
def print (d : Bool) (z : W) :=
  if Flags.marked z then grown d z else Elevator.Middle.expand z
def emit (d : Bool) (z : W) := (print d z).encode
def fibre (d : Bool) (z : W) (y : Space) :=
  if Flags.marked z then {p | p∈cube (print d z) ∧ Spot.proj z p=y}
  else {p | p∈cube (print d z) ∧ p=y}

def problem : Language := {z | ¬IsPreconnected (cube (print false z))}
def critical (z : W) (y : Space) :=
  y∈cube (Elevator.Middle.expand z) ∧ ¬IsPreconnected (fibre false z y)

theorem raw (d : Bool) (w : W) : print d (board w)=Seam.formula (source (board w)) d (board w) :=
  ite_eq_left (Flags.entry _)
theorem actual (d : Bool) (w : W) (y : Space) :
    fibre d (board w) y=Seam.fibre (source (board w)) d w y := by
  rw [fibre,ite_eq_left (Flags.entry _),raw];rfl

theorem flat (z : W) : IsPreconnected (cube (Elevator.Middle.expand z)) := by
  by_cases h : (cube (Elevator.Middle.expand z)).Nonempty
  · obtain ⟨p,t⟩ := h
    have v : IsPathConnected (cube (Elevator.Middle.expand z)) :=
      ⟨p,t,fun q k => ⟨_,Subdivision.segment t k⟩⟩
    exact v.isConnected.2
  rw [Set.not_nonempty_iff_eq_empty.mp h];exact isPreconnected_empty

theorem answer (z : W) : z∈problem ↔ Flags.marked z ∧ equality z := by
  by_cases h : Flags.marked z
  · obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,h⟩
    rw [and_iff_right h]
    change ¬IsPreconnected (cube (print false (board w))) ↔ _
    rw [raw]
    exact (comparison w (show 0<width (board w) from Nat.succ_pos _) _ _).1
  simp [problem,print,h,flat z]

theorem localizes (z : W) (y : Space) : critical z y ↔ z∈problem ∧ y=0 := by
  rw [answer]
  by_cases h : Flags.marked z
  · obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,h⟩
    let z := board w
    have a : 0<width z := Nat.succ_pos _
    have j := comparison w a (left z) (right z)
    rw [critical,actual,and_iff_right h]
    by_cases e : y=0
    · subst y
      rw [and_iff_left rfl,and_iff_right (Flags.zero_base _)]
      exact j.2.1.trans (test a _ _)
    have p (k : y∈cube (Elevator.Middle.expand z)) :
        IsPreconnected (Seam.fibre (source z) false w y) := by
      have u : ContractibleSpace ↥(Seam.fibre (source z) false w y) := j.2.2.2.2 y k false (.inr e)
      exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
    exact iff_of_false (fun q => q.2 (p q.1)) (fun q => e q.2)
  have u : fibre false z y⊆{y} := by rw [fibre,ite_eq_right h];exact fun _ e => e.2
  have s : (fibre false z y).Subsingleton := fun _ a _ b => (show _=y from u a).trans (show _=y from u b).symm
  exact iff_of_false (fun t => t.2 s.isPreconnected) (fun t => h t.1.1)

end
end KnotRoundTrip.Next.Fence
