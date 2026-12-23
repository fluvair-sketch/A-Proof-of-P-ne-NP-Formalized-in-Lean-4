import PNP.ClockBridge
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A lossless view of the occupied part of a work or an output tape.
Its finite capacity is an analysis parameter and need not be computed
by the machine. No tape's contents, including output, are free. -/
namespace KnotRoundTrip.Next.Multiple
open Complexity
open PNP.ClockBridge
open PNP.TriangleSimulation (symbolAt orbit)
noncomputable section
variable {n S : ℕ}

abbrev Cache (S : ℕ) := Fin (S+2) × (Fin (S+2) → Γ)
def pack (S : ℕ) (t : Complexity.Tape) : Cache S :=
  (⟨min t.head (S+1),by omega⟩,fun i => t.cells i.val)
def restore (v : Cache S) : Complexity.Tape :=
  ⟨v.1.val, fun j => if z : j < S+2 then v.2 ⟨j,z⟩ else Γ.blank⟩

theorem position {t : Complexity.Tape} (h : t.head ≤ S+1) :
    (restore (pack S t)).head=t.head := min_eq_left h

theorem known (t : Complexity.Tape) {i : ℕ} (h : i < S+2) :
    (restore (pack S t)).cells i=t.cells i := by rw [restore];simp [h,pack]

theorem seen {t : Complexity.Tape} (h : t.head ≤ S+1) :
    (restore (pack S t)).read=t.read := by
  rw [Complexity.Tape.read,position h,known _ (by omega)]
  rfl

theorem writing {t : Complexity.Tape} (h : t.head ≤ S+1) (x : Γ) (d : Dir3) :
    pack S ((restore (pack S t)).writeAndMove x d)=pack S (t.writeAndMove x d) := by
  apply Prod.ext
  · apply Fin.ext
    cases d <;> simp [pack,Complexity.Tape.writeAndMove,Complexity.Tape.move,
      Complexity.Tape.write_head,restore,min_eq_left h]
  funext i
  change ((restore (pack S t)).writeAndMove x d).cells i.val=(t.writeAndMove x d).cells i.val
  rw [Complexity.Tape.writeAndMove,Complexity.Tape.writeAndMove,Complexity.Tape.move_cells,
      Complexity.Tape.move_cells,Complexity.Tape.write,Complexity.Tape.write,position h]
  split
  · exact known t i.isLt
  simp only
  by_cases l : i.val=t.head
  · simp [l]
  rw [Function.update_of_ne l,Function.update_of_ne l]
  exact known t i.isLt

def decode (s : Fin 5) : Γ :=
  if s=0 then Γ.zero else if s=1 then Γ.one else if s=3 then Γ.start else Γ.blank

theorem original (w : List Bool) (i : ℕ) :
    decode (symbolAt w i)=(Complexity.Tape.init (w.map Γ.ofBool)).cells i := by
  cases i with
  | zero => rfl
  | succ i =>
    change decode (symbolAt w (Int.ofNat (i+1)))=_
    rw [Complexity.Tape.init_cells_succ,List.getElem?_map]
    cases h : w[i]? with
    | none => simp [symbolAt,h];rfl
    | some b => cases b <;> simp [symbolAt,h] <;> rfl

/-- The finite controller carries the actual state, n work snapshots,
and one output snapshot. Its sole moving head is exactly the source
input head, not a sweep simulation. -/
abbrev Frame (M : TM n) (S : ℕ) := M.Q × (Fin n → Cache S) × Cache S

def capture (M : TM n) (S : ℕ) (c : Cfg n M.Q) : Frame M S :=
  (c.state,(fun i => pack S (c.work i)),pack S c.output)

def act (M : TM n) (p : Frame M S) (i : Γ) :=
  M.δ p.1 i (fun j => (restore (p.2.1 j)).read) (restore p.2.2).read
def advance (M : TM n) (p : Frame M S) (i : Γ) : Frame M S :=
  let a := act M p i
  (a.1,(fun j => pack S ((restore (p.2.1 j)).writeAndMove
    (a.2.1 j) (a.2.2.2.2.1 j))),pack S ((restore p.2.2).writeAndMove a.2.2.1 a.2.2.2.2.2))
def finish (M : TM n) (p : Frame M S) :=
  if p.1=M.qhalt then some (decide ((restore p.2.2).cells 1=Γ.zero)) else none

def single (M : TM n) (S : ℕ) : OneHead where
  states := Fintype.card (Frame M S)
  symbols := 1
  entry := Fintype.equivFin _ (capture M S (M.initCfg []))
  seed := fun _ => 0
  delta := fun q s _ =>
    let z := (Fintype.equivFin (Frame M S)).symm q
    (Fintype.equivFin _ (advance M z (decode s)),0,(act M z (decode s)).2.2.2.1)
  result := fun q => finish M ((Fintype.equivFin (Frame M S)).symm q)

theorem capacity (M : TM n) (S : ℕ) :
    (single M S).states=Fintype.card M.Q*((S+2)*4^(S+2))^(n+1) := by
  have gamma : Fintype.card Γ=4 := by decide
  change Fintype.card (Frame M S)=_
  simp only [Frame,Cache,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,gamma]
  rw [pow_succ _ n]

end
end KnotRoundTrip.Next.Multiple
