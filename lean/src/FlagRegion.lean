import FlagEntry
import FlagBend

/-! Region is all of B or the entire low part of A. Work over
all base points together. Every map of the deformation preserves
the public projection and fixes its specified section pointwise. -/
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

def region (G : Graph) (d : Bool) (w : W) :=
  {p | p∈cube (formula G d (board w)) ∧ (d=false → p 2=0)}
abbrev Region (G : Graph) (d : Bool) (w : W) := ↥(region G d w)
abbrev Action (G : Graph) (d : Bool) (w : W) := C(Region G d w,Space)
def shown (a : Region G d w) := proj (board w) a.val
def get (a : Region G d w) := read G (board w) a.val
def put (a : Region G d w) := insertAt G d (board w) (shown a)
def anchor (a : Region G d w) := put a (base,0)
def preserved (a : Region G d w) (p : Space) :=
  p∈region G d w ∧ proj (board w) p=shown a ∧ (a.val=anchor a → p=a.val)
def stays (f : Action G d w) := ∀ a, preserved a (f a)

variable {a : Region G d w} {v : Space×Space}

theorem show_c : Continuous (shown (G:=G) (d:=d) (w:=w)) :=
  (Spot.continuous_maps _).1.comp continuous_subtype_val
theorem get_c : Continuous (get (G:=G) (d:=d) (w:=w)) :=
  (c_read _ _).comp continuous_subtype_val
theorem put_c {T : Type*} [TopologicalSpace T] {u : T → Region G d w} {v : T → Space×Space}
    (c : Continuous u) (h : Continuous v) :
    Continuous (fun s => put (u s) (v s)) :=
  c_insert _ _ _ h (show_c.comp c)

theorem real (a : Region G d w) : a.val∈fiber G d (board w) (shown a) := ⟨a.2.1,rfl⟩

def permitted (a : Region G d w) (v : Space×Space) :=
  v∈model G ∧ (d=false → v.2 0=0) ∧ (v.2 0=0 ∨ shown a=0) ∧
    (a.val=anchor a → v=(base,0))

theorem restored (f : a.val=anchor a) : get a=(base,0) := by
  rw [get,f,anchor,put,scanned (base_low G)]

theorem readable (a : Region G d w) : permitted a (get a) := by
  have r := corners (real a)
  exact ⟨r.1,fun h => (zero_wire _ _ _).trans (a.2.2 h),r.2.1.2,restored⟩

theorem placed (b : permitted a v) : preserved a (put a v) := by
  have l := section_ok_real b.1 (projection a.2.1)
    (d:=d) ⟨fun h => .inl (b.2.1 h),b.2.2.1⟩
  exact ⟨⟨l.1,b.2.1⟩,l.2,fun f => (congrArg (put a) (b.2.2.2 f)).trans f.symm⟩

def copy (G : Graph) (d : Bool) (w : W) : Action G d w :=
  ⟨Subtype.val,continuous_subtype_val⟩
def cut3 (G : Graph) (d : Bool) (w : W) : Action G d w :=
  ⟨fun a => clear a.val,c_clear.comp continuous_subtype_val⟩
def packAt (G : Graph) (d : Bool) (w : W) : Action G d w :=
  ⟨fun a => put a (get a),put_c continuous_id get_c⟩
def flat (G : Graph) (d : Bool) (w : W) : Action G d w :=
  ⟨fun a => put a ((get a).1,0),put_c continuous_id
    ((continuous_fst.comp get_c).prodMk continuous_const)⟩
def target (G : Graph) (d : Bool) (w : W) : Action G d w :=
  ⟨anchor,put_c continuous_id continuous_const⟩

theorem stage {f g : Action G d w} (H : I×Region G d w → Space)
    (c : Continuous H) (l : ∀ a, H (0,a)=f a) (r : ∀ a, H (1,a)=g a)
    (h : ∀ t a, preserved a (H (t,a))) : f.HomotopicWith g stays :=
  ⟨⟨⟨⟨H,c⟩,l,r⟩,h⟩⟩

end
end KnotRoundTrip.Next.Flags
