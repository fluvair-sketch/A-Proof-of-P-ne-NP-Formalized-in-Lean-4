import SingleReply
import CapTravel

/-! Observations are genuine fibres of the single printed formula.
They fix the switch, side, tag and four address positions. Every
other coordinate, including the SAT witness, remains hidden. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start challenge)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

structure Slot where
  mode : Bool
  side : Bool
  tag : Bool
  hi : Bool
  four : Bool
  two : Bool
  lo : Bool

def key (d : Slot) (z : Bits) (u : TotalAssignment) :=
  u (Overall.N z)=d.mode ∧ Gate.marks (data z u) d.side d.tag d.hi d.four d.two d.lo
def ok (z : Bits) (d : Slot) (u : TotalAssignment) :=
  CNF.evalTotal u (formula z)=true ∧ key d z u
def peak : Slot := ⟨false,true,true,true,false,false,true⟩
def occupied (z : Bits) (d : Slot) :=
  observes z d.mode d.side d.tag d.hi d.four d.two d.lo
def space (A : TotalAssignment → Prop) : Set Space :=
  {p | Chambers.Geo.unit p ∧ ∀ u, corner p u → A u}
def full (z : Bits) (d : Slot) := space (ok z d)
def region (z : Bits) (d : Slot) := {p | p∈cube (formula z) ∧ ∀ u, corner p u → key d z u}

variable {d : Slot}
theorem trim_ok (h : ok z d u) : ok z d (trim (size z) u) := by
  obtain ⟨v,g,m⟩ := h
  have e := top_width z
  have t (i : ℕ) (k : i≤8) : data z (trim (size z) u) i=data z u i :=
    ite_eq_left (show i+1+Overall.N z<Chambers.width (formula z) by omega)
  refine ⟨(Chambers.full v).2,(ite_eq_left
    (show Overall.N z<Chambers.width (formula z) by omega)).trans g,?_⟩
  rw [Gate.marks,t 7 (by decide),t 8 (by decide),t 3 (by decide),
    t 0 (by decide),t 1 (by decide),t 4 (by decide)]
  exact m

theorem inside_region (h : p∈region z d) : p∈full z d :=
  ⟨h.1.1,fun a v => ⟨(h.1.2 a v).2,h.2 a v⟩⟩
theorem exists_iff (z : Bits) (d : Slot) : (region z d).Nonempty ↔ occupied z d := by
  constructor
  · rintro ⟨p,g⟩
    exact ⟨_,(inside_region g).2 _ (round p)⟩
  rintro ⟨a,g,k⟩
  have t := Chambers.full g
  refine ⟨_,Chambers.Geo.include_vertex t,fun u e => ?_⟩
  have eq : u=trim (size z) a := funext fun i => agree e _ rfl
  rw [eq];exact (trim_ok (d:=d) ⟨g,k⟩).2

def shorten (z : Bits) (p : Space) : Space :=
  fun i => if i<size z then p i else 0
theorem shorten_c (z : Bits) : Continuous (shorten z) := by
  apply continuous_pi
  intro i
  by_cases e : i<size z
  · simp only [shorten,ite_eq_left e];exact continuous_apply _
  simp only [shorten,ite_eq_right e];exact continuous_const

theorem short (g : p∈full z d) : shorten z p∈region z d := by
  have k : Chambers.Geo.unit (shorten z p) := by
    intro i;rw [shorten];split
    · exact g.1 _
    exact ⟨le_rfl,zero_le_one⟩
  have each (u) (e : corner (shorten z p) u) : ok z d u := by
    let a := fun i => if i<size z then u i else pick p i
    have q : corner p a := by
      intro i
      by_cases t : i<size z
      · simpa only [a,shorten,ite_eq_left t] using e i
      simpa only [a,ite_eq_right t] using round p i
    have v : u=trim (size z) a := by
      funext i;unfold trim a;split
      · rfl
      next t => exact (e i).1 (ite_eq_right t)
    rw [v];exact trim_ok (g.2 a q)
  exact ⟨⟨k,fun u e => ⟨fun i t => (e i).1 (ite_eq_right (not_lt.mpr t)),(each u e).1⟩⟩,
    fun u e => (each u e).2⟩

theorem compact (h : p∈region z d) : shorten z p=p := by
  funext i
  rw [shorten];split
  · rfl
  next e => exact (Chambers.Geo.finite_support h.1 _ (le_of_not_gt e)).symm

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
