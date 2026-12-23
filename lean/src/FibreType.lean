import FibreMiddle

/-! The literal low fibre of the newly regenerated board has
the homotopy type of the clause-wise realization of the current
challenge. Its derivation uses both directions of a homotopy
equivalence, rather than connectivity alone. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

namespace Top
variable {x y w : Lit} {d e : Bool} {k : ℕ}

abbrev Responses (z : Bits) := ↥(direct (task z))
abbrev High (z : Bits) := ↥(full z peak)
def front (z : Bits) : C(High z,Responses z) :=
  ⟨fun p => ⟨_,projects p.2⟩,((read_c _).comp continuous_subtype_val).subtype_mk _⟩
def back (g : Overall.clean z) : C(Responses z,High z) :=
  ⟨fun p => ⟨_,ready g p.2⟩,((fill_c _).comp continuous_subtype_val).subtype_mk _⟩

theorem right (g : Overall.clean z) (h : q∈direct (task z)) (t : I) :
    line q (read z (fill z q)) t∈direct (task z) := by
  obtain ⟨s,v⟩ := along h.1 (projects (ready g h)).1 t
  refine ⟨s,fun i x y w b => ?_⟩
  obtain ⟨a,c,d⟩ := bounds b
  have u (r : Lit) (p : r.var+6<base z) (l : on q r) :
      on (line q (read z (fill z q)) t) r := by
    have f : read z (fill z q) r.var=q r.var := (placed p q).trans (fixes (b:=r.sign) l)
    exact (v r.var f.symm).trans l
  exact (h.2 _ _ _ _ b).imp (u _ a) (fun k => k.imp (u _ c) (u _ d))

theorem undo (g : Overall.clean z) :
    (ContinuousMap.id _).Homotopic ((back g).comp (front z)) := by
  have c : Continuous (fun u : I×High z => u.2.val) := continuous_subtype_val.comp continuous_snd
  have v : Continuous (fun u : I×High z => stretch z u.2.val) := (stretch_c z).comp c
  have k : Continuous (fun u : I×High z => fill z (read z u.2.val)) :=
    (fill_c z).comp ((read_c z).comp c)
  have f : travel (full z peak) Subtype.val (fun p : High z => stretch z p.val) :=
    ⟨fun u => line u.2.val (stretch z u.2.val) u.1,Flags.line_c c v continuous_fst,
      fun u => stretches u.2.2 u.1,fun _ => _root_.Path.source _,fun _ => _root_.Path.target _⟩
  have n : travel (full z peak) (fun p : High z => stretch z p.val)
      (fun p => fill z (read z p.val)) :=
    ⟨fun u => line (stretch z u.2.val) (fill z (read z u.2.val)) u.1,
      Flags.line_c v k continuous_fst,fun u => legal g u.2.2 u.1,
      fun _ => _root_.Path.source _,fun _ => _root_.Path.target _⟩
  exact (f.trans n).pack (fun _ => rfl) (fun _ => rfl)

def complete (g : Overall.clean z) : High z ≃ₕ Responses z where
  toFun := front z
  invFun := back g
  left_inv := (undo g).symm
  right_inv := by
    symm
    have c : Continuous (fun u : I×Responses z => u.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have k : Continuous (fun u : I×Responses z => read z (fill z u.2.val)) :=
      (read_c z).comp ((fill_c z).comp c)
    exact Flags.sweep (fun u => line u.2.val (read z (fill z u.2.val)) u.1)
      (Flags.line_c c k continuous_fst) (fun u => right g u.2.2 u.1)
      (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _)

def physical (g : Overall.clean z) : ↥(region z peak) ≃ₕ Responses z :=
  (ordinary z peak).symm.trans (complete g)

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
