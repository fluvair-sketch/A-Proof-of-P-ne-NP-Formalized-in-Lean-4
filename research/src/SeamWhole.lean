import SeamSection

/-! A genuine physical 3-CNF realization. The maps below go
between sets of real solutions in the original ambient space and
the small model. The contraction of the redundant coordinates
can keep any one specified visible projection fixed. -/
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

variable {b : Bool}

def detect (G : Graph) (d : Bool) (u : admissible w b y) :
    C(Piece G d w b y,Web G d y) :=
  ⟨fun x => ⟨readout G (board w) x.val,chosen u x.property⟩,
    ((continuous_readout _ _).comp continuous_subtype_val).subtype_mk _⟩
def printState (G : Graph) (d : Bool) (u : admissible w b y) :
    C(Web G d y,Piece G d w b y) :=
  ⟨fun a => ⟨assemble G (board w) y a.val,lift a.property u⟩,
    ((assemble_c _ _ _).comp continuous_subtype_val).subtype_mk _⟩

theorem compress (G : Graph) (d : Bool) (u : admissible w b y) :
    let f := (printState G d u).comp (detect G d u)
    (ContinuousMap.id _).Homotopic f := by
  let f := (printState G d u).comp (detect G d u)
  let X := Piece G d w b y
  have c : Continuous (fun x : I×X => x.2.val) := continuous_subtype_val.comp continuous_snd
  have h : travel (sector G d w b y) Subtype.val (fun p : X => Flags.clear p.val) :=
    ⟨fun x => Chambers.Geo.line x.2.val (Flags.clear x.2.val) x.1,
      Flags.line_c c (Flags.c_clear.comp c) continuous_fst,fun x => first x.2.property x.1,
      fun _ => _root_.Path.source _,fun _ => _root_.Path.target _⟩
  have g : travel (sector G d w b y) (fun p : X => Flags.clear p.val) (fun p => (f p).val) := by
    refine ⟨fun x => Chambers.Geo.line (Flags.clear x.2.val) (f x.2).val x.1,
      Flags.line_c (Flags.c_clear.comp c)
        (continuous_subtype_val.comp (f.continuous.comp continuous_snd)) continuous_fst,
        ?_,fun _ => _root_.Path.source _,fun _ => _root_.Path.target _⟩
    rintro ⟨t,p⟩
    have m := chosen u p.property
    have e : readout G (board w) (f p).val=readout G (board w) p.val :=
      stored m.1 _ _
    refine hold (clean p.2) (f p).2 ((clear_read _ _ _).trans e.symm) (Flags.cleared p.val) ?_ t
    change assemble G (board w) y _ 3=0
    rw [assemble,before (far _ _).1];exact Flags.fixed_insert _ _ _ _ _
  exact (h.trans g).pack (fun _ => rfl) (fun _ => rfl)

def physical (G : Graph) (d : Bool) (u : admissible w b y) :
    Piece G d w b y ≃ₕ Web G d y where
  toFun := detect G d u
  invFun := printState G d u
  left_inv := (compress G d u).symm
  right_inv := by
    have f : (detect G d u).comp (printState G d u)=ContinuousMap.id _ := by
      apply ContinuousMap.ext
      exact fun a => Subtype.ext (stored a.2.1 _ _)
    rw [f]

def fibre (G : Graph) (d : Bool) (w : W) (y : Space) :=
  {p | p∈space G d w ∧ proj (board w) p=y}
theorem whole (G : Graph) (d : Bool) (w : W) :
    Nonempty (↥(space G d w) ≃ₕ Web G d 0) := by
  have e : sector G d w false 0=space G d w := by ext;simp [sector]
  rw [←e]
  exact ⟨physical G d ⟨Flags.zero_base _,.inr rfl⟩⟩
theorem point (G : Graph) (d : Bool) (w : W) (h : y∈cube (Elevator.Middle.expand (board w))) :
    Nonempty (↥(fibre G d w y) ≃ₕ Web G d y) := by
  have e : sector G d w true y=fibre G d w y := by ext;simp [sector,fibre]
  rw [←e]
  exact ⟨physical G d ⟨h,.inl rfl⟩⟩

def primitive (G : Graph) : Marked G ≃ₕ ↥(Flags.simplex G) :=
  ((shape G).trans (Flags.splitter G)).trans (Flags.normalized G).toHomotopyEquiv

theorem topology (G : Graph) (w : W) :
    Nonempty (↥(space G false w) ≃ₕ ↥(Flags.simplex G)) ∧
    ContractibleSpace ↥(space G true w) ∧
    Nonempty (↥(fibre G false w 0) ≃ₕ ↥(Flags.simplex G)) ∧
    ∀ y∈cube (Elevator.Middle.expand (board w)), ∀ d,
      (d=true ∨ y≠0) → ContractibleSpace ↥(fibre G d w y) := by
  have t : ContractibleSpace (Web G true 0) := trivial G (.inl rfl)
  refine ⟨⟨(whole G false w).some.trans (primitive G)⟩,
    (whole G true w).some.contractibleSpace_iff.mpr t,
    ⟨(point G false w (Flags.zero_base w)).some.trans (primitive G)⟩,fun y p d v => ?_⟩
  exact (point G d w p).some.contractibleSpace_iff.mpr (trivial G v)

end
end KnotRoundTrip.Next.Seam
