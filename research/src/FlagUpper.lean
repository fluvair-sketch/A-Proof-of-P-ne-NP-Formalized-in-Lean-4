import FlagFace

/-! Over the unique marked point, the switch-one part of either
actual exact 3-CNF realizes the original graph. -/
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

open scoped ContinuousMap

def extract (G : Graph) (d : Bool) (w : W) : C(↥(top G d (board w)),↥(high G)) :=
  ⟨fun p => ⟨read G (board w) p.val,top_read p.property⟩,
    ((c_read _ _).comp continuous_subtype_val).subtype_mk _⟩

def native (G : Graph) (d : Bool) (w : W) : C(↥(high G),↥(top G d (board w))) :=
  ⟨fun p => ⟨insertAt G d (board w) 0 p.val,section_top p.property w d⟩,
    (c_insert _ _ _ continuous_subtype_val continuous_const).subtype_mk _⟩

def product (G : Graph) (d : Bool) (w : W) : ↥(top G d (board w)) ≃ₕ ↥(high G) where
  toFun := extract G d w
  invFun := native G d w
  left_inv := by
    symm
    let f := (native G d w).comp (extract G d w)
    let P := ↥(top G d (board w))
    have c : Continuous (fun s : I×P => (f s.2).val) :=
      continuous_subtype_val.comp (f.continuous.comp continuous_snd)
    refine sweep (fun s : I×P => Chambers.Geo.line s.2.val (f s.2).val s.1)
      (line_c (continuous_subtype_val.comp continuous_snd) c continuous_fst)
      ?_ (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _)
    rintro ⟨t,p⟩
    obtain ⟨u,m⟩ := Chambers.Geo.along p.2.1.1.1 (f p).2.1.1.1 t
    have e : read G (board w) (f p).val=read G (board w) p.val :=
      scanned (top_read p.2).1 _ _ _
    have h := common p.2.1 (f p).2.1 e.symm
      ((m 3 ((zero_three p.2).trans (zero_three (f p).2).symm)).trans (zero_three p.2)) m u
    exact ⟨h.1,h.2.trans p.2.2⟩
  right_inv := by
    have e : (extract G d w).comp (native G d w)=ContinuousMap.id _ := by
      apply ContinuousMap.ext
      exact fun p => Subtype.ext (scanned p.2.1 _ _ _)
    rw [e]

def realization (G : Graph) (d : Bool) (w : W) :
    ↥(top G d (board w)) ≃ₕ ↥(simplex G) :=
  ((product G d w).trans (splitter G)).trans (normalized G).toHomotopyEquiv

end
end KnotRoundTrip.Next.Flags
