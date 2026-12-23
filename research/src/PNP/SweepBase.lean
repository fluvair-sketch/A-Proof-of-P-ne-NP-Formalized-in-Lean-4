import PNP.ClockBridge

/-! A finite controller over a single half-line of symbols. `d` sees the
origin flag and the scanned symbol only. Arithmetic positions occur in the
semantics, never as inputs to the controller. -/
namespace PNP.Sweep
open Complexity PNP.TriangleSimulation

structure Controller (Q A : Type) where
  entry : Q
  seed : Fin 5 → A
  d : Q → Bool → A → Q × A × Dir3
  result : Q → Option Bool

structure Frame (Q A : Type) where
  q : Q
  pos : ℕ
  mem : ℕ → A

def motion (i : ℕ) : Dir3 → ℕ
  | .left => i - 1
  | .right => i + 1
  | .stay => i

variable {Q A : Type}

def initial (P : Controller Q A) (w : Word) : Frame Q A :=
  ⟨P.entry, 0, fun i => P.seed (symbolAt w (i : ℤ))⟩

def advance (P : Controller Q A) (x : Frame Q A) : Frame Q A :=
  match P.result x.q with
  | some _ => x
  | none =>
    let cmd := P.d x.q (decide (x.pos = 0)) (x.mem x.pos)
    ⟨cmd.1, motion x.pos cmd.2.2, Function.update x.mem x.pos cmd.2.1⟩

abbrev Lane := Fin 3
abbrev Cell := Lane → Γ × Bool
abbrev Tracks := Lane → Tape

def pack (ts : Tracks) (i : ℕ) : Cell := fun l => ((ts l).cells i, decide (i = (ts l).head))

/-- The empty write is a genuine read-only command. -/
def edit (t : Tape) (w : Option Γ) (d : Dir3) : Tape :=
  match w with
  | none => t.move d
  | some s => (t.write s).move d

def erase (c : Cell) (l : Lane) (atZero : Bool) (w : Option Γ) : Cell :=
  Function.update c l ((if atZero then (c l).1 else w.getD (c l).1), false)

def deposit (c : Cell) (l : Lane) : Cell := Function.update c l ((c l).1, true)

def erased (ts : Tracks) (l : Lane) (w : Option Γ) : ℕ → Cell :=
  let i := (ts l).head
  Function.update (pack ts) i (erase (pack ts i) l (decide (i=0)) w)

def edited (ts : Tracks) (l : Lane) (w : Option Γ) (d : Dir3) : Tracks :=
  Function.update ts l (edit (ts l) w d)

end PNP.Sweep
