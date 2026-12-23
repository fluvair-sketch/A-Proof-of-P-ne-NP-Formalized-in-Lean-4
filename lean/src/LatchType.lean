import LatchSpace
import LatchPrint

/-! A projection-preserving homotopy equivalence. First move along
one edge. Then shorten the unused tail. Every allowed collection
of visible base points is respected, in particular a single fibre. -/
namespace KnotRoundTrip.Next.Latch
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best ports Built Public)
open Flags (Graph startAt site wire)
open Spot.Free (board)
open Seam (post endAt)
open Shores (span payload)
open Chambers (width vertex trim)
open Chambers.Geo (Space cube corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {w z x v : W} {a b : TotalAssignment} {i j : ℕ}
open Chambers.Geo (unit pick line along finite_support)
variable {p q y : Space}

open Seam (travel)
def over (φ : CNF) (z : W) (U : Set Space) := {p | p∈cube φ ∧ Spot.proj z p∈U}
abbrev New (G : Graph) (d : Bool) (z : W) (U : Set Space) := ↥(over (formula G d z) z U)
abbrev Old (G : Graph) (d : Bool) (z : W) (U : Set Space) := ↥(over (Seam.formula G d z) z U)
variable {U : Set Space}

theorem descend (h : p∈over (formula G d z) z U) (t : I) :
    line p (down p) t∈over (formula G d z) z U := by
  obtain ⟨s,e⟩ := along h.1.1 (clean h.1.1) t
  have u : align G d z (line p (down p) t) p := fun _ v => e _ (direct _ v).symm
  refine ⟨Spot.convex_edge h.1 (lower h.1) (j:=0) ?_ e s,?_⟩
  · exact fun _ l => (ite_eq_right l).symm
  rw [projected u];exact h.2

theorem collapse (h : p∈over (formula G d z) z U) (t : I) :
    line (down p) (down (up G d z p)) t∈over (formula G d z) z U := by
  have v := lower h.1
  have u := lift (project h.1)
  obtain ⟨s,e⟩ := along v.1 u.1 t
  have f : align G d z (line (down p) (down (up G d z p)) t) p := fun _ l =>
    (e _ ((direct _ l).trans ((keep _ l).symm.trans (direct _ l).symm))).trans (direct _ l)
  have b : bounded (formula G d z) (line (down p) (down (up G d z p)) t) :=
    fun i l => (e i ((finite_support v _ l).trans (finite_support u _ l).symm)).trans
      (finite_support v _ l)
  refine ⟨right (transfer (after h.1) (fun i m => (f i m).symm)) s b (e _ rfl),?_⟩
  rw [projected f];exact h.2

def pull (G : Graph) (d : Bool) (z : W) (U : Set Space) : C(New G d z U,Old G d z U) :=
  ⟨fun p => ⟨up G d z p.val,project p.2.1,by
    rw [projected (G:=G) (d:=d) (z:=z) (p:=up G d z p.val) (q:=p.val) (fun _ l => keep _ l)]
    exact p.2.2⟩,((c_up G d z).comp continuous_subtype_val).subtype_mk _⟩
def push (G : Graph) (d : Bool) (z : W) (U : Set Space) : C(Old G d z U,New G d z U) :=
  ⟨fun p => ⟨down p.val,lift p.2.1,by
    rw [projected (G:=G) (d:=d) (z:=z) (p:=down p.val) (q:=p.val) (fun _ l => direct _ l)]
    exact p.2.2⟩,(c_down.comp continuous_subtype_val).subtype_mk _⟩

theorem contract (G : Graph) (d : Bool) (z : W) (U : Set Space) :
    (ContinuousMap.id _).Homotopic ((push G d z U).comp (pull G d z U)) := by
  let S := over (formula G d z) z U
  let X := New G d z U
  have c : Continuous (fun x : I×X => x.2.val) := continuous_subtype_val.comp continuous_snd
  have f : travel S Subtype.val (fun p : X => down p.val) :=
    ⟨fun t => line t.2.val (down t.2.val) t.1,Flags.line_c c (c_down.comp c) continuous_fst,
      fun t => descend t.2.2 t.1,fun _ => _root_.Path.source _,fun _ => _root_.Path.target _⟩
  have g : travel S (fun p : X => down p.val) (fun p => down (up G d z p.val)) :=
    ⟨fun t => line (down t.2.val) (down (up G d z t.2.val)) t.1,
      Flags.line_c (c_down.comp c) (c_down.comp ((c_up _ _ _).comp c)) continuous_fst,
      fun t => collapse t.2.2 t.1,fun _ => _root_.Path.source _,fun _ => _root_.Path.target _⟩
  exact (f.trans g).pack (fun _ => rfl) (fun _ => rfl)

def equivalent (G : Graph) (d : Bool) (z : W) (U : Set Space) :
    New G d z U ≃ₕ Old G d z U where
  toFun := pull G d z U
  invFun := push G d z U
  left_inv := (contract G d z U).symm
  right_inv := by
    have e : (pull G d z U).comp (push G d z U)=ContinuousMap.id _ := by
      apply ContinuousMap.ext
      exact fun a => Subtype.ext (fixed a.2.1)
    rw [e]

theorem full (G : Graph) (d : Bool) (z : W) :
    Nonempty (↥(cube (formula G d z)) ≃ₕ ↥(cube (Seam.formula G d z))) := by
  have e (φ : CNF) : over φ z Set.univ=cube φ := by ext;simp [over]
  rw [←e,←e (Seam.formula G d z)]
  exact ⟨equivalent _ _ _ _⟩
def fibre (d : Bool) (z : W) (y : Space) := {p | p∈cube (print d z) ∧ Spot.proj z p=y}
theorem at_point (d : Bool) (w : W) (y : Space) :
    Nonempty (↥(fibre d (board w) y) ≃ₕ ↥(Seam.fibre (Fence.source (board w)) d w y)) := by
  rw [fibre,identified]
  exact ⟨equivalent _ _ _ {y}⟩
end
end KnotRoundTrip.Next.Latch
