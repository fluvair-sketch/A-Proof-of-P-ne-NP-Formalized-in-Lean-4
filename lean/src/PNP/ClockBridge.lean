import PNP.TriangleSimulation
import Complexitylib.Classes.P.Defs
import Complexitylib.Models.TuringMachine.Deterministic

/-!
# From standard P to a triangular clock

`TM.exists_singleTape_decidesInTime` reduces the number of *work* tapes to
one. Input, work and output still have independent heads. `MarkedSweep` is
the exact three-head to one-head simulation, including the return to the
physical origin. `PNP.MarkedSweep` proves this specification and discharges
the parameter of `captured_of_mem_P_of_sweep`.

The clock exponent and the finite table may depend on the decider, never on
the input. There is no assumption about a common degree for FP functions.
-/

namespace PNP.ClockBridge

open Complexity PNP.TriangleSimulation

/-- Absorb both the asymptotic constant and the exceptional finite prefix.
The shift by two matters even for the empty word and constant-time machines. -/
theorem shifted_clock {f : Nat → Nat} {d : Nat} (h : BigO f (· ^ d)) :
    ∃ e : Nat, 0 < e ∧ ∀ n, f n ≤ (n + 2) ^ e := by
  obtain ⟨c, N, hc⟩ := BigO.exists_nat_bound h
  let a := max c ((Finset.range N).sup f)
  refine ⟨a + (d + 1), by omega, ?_⟩
  intro n
  have ha : a ≤ (n + 2) ^ a :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by omega) a)
  rw [pow_add]
  by_cases hn : n < N
  · have hsmall : f n ≤ a := Nat.le_trans
      (Finset.le_sup (f := f) (Finset.mem_range.mpr hn)) (Nat.le_max_right _ _)
    exact Nat.le_trans (Nat.le_trans hsmall ha)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · exact Nat.le_trans (hc n (Nat.le_of_not_gt hn))
      (Nat.mul_le_mul (Nat.le_trans (Nat.le_max_left _ _) ha)
        (Nat.le_trans (Nat.pow_le_pow_left (show n ≤ n + 2 by omega) d)
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))))

/-- A physical one-head machine. Each site has a permanent input label and
one writable symbol. The transition sees only the state and the two fields
of the scanned site. `some b` is a terminal state reporting bit `b`. -/
structure OneHead where
  states : Nat
  symbols : Nat
  entry : Fin states
  seed : Fin 5 → Fin symbols
  delta : Fin states → Fin 5 → Fin symbols → Fin states × Fin symbols × Dir3
  result : Fin states → Option Bool

namespace OneHead

variable (P : OneHead)

structure Config where
  control : Fin P.states
  pos : Int
  label : Int → Fin 5
  tape : Int → Fin P.symbols

def start (w : Word) : P.Config :=
  ⟨P.entry, 0, symbolAt w, fun i => P.seed (symbolAt w i)⟩

def tick (q : Fin P.states) (s : Fin 5) (a : Fin P.symbols) :
    Fin P.states × Fin P.symbols × Dir3 :=
  match P.result q with
  | none => P.delta q s a
  | some _ => (q, a, .stay)

def action (c : P.Config) := P.tick c.control (c.label c.pos) (c.tape c.pos)

def move (i : Int) : Dir3 → Int
  | .left => i - 1
  | .right => i + 1
  | .stay => i

def next (c : P.Config) : P.Config :=
  ⟨(P.action c).1, move c.pos (P.action c).2.2, c.label,
    fun i => if i = c.pos then (P.action c).2.1 else c.tape i⟩

theorem stopped (c : P.Config) {b : Bool} (h : P.result c.control = some b) :
    P.next c = c := by
  have he : P.action c = (c.control, c.tape c.pos, Dir3.stay) := by
    simp [action, tick, h]
  have ht : (fun i => if i = c.pos then c.tape c.pos else c.tape i) = c.tape := by
    funext i
    by_cases hi : i = c.pos <;> simp [hi]
  unfold next
  rw [he]
  dsimp only [move]
  rw [ht]

/-- A cell carries the control state exactly when the head is here. -/
abbrev Cell := Fin 5 × Fin P.symbols × Option (Fin P.states)

def line (c : P.Config) (i : Int) : P.Cell :=
  (c.label i, c.tape i, if i = c.pos then some c.control else none)

def writeAt (x : P.Cell) : Fin P.symbols :=
  match x.2.2 with
  | none => x.2.1
  | some q => (P.tick q x.1 x.2.1).2.1

def send (d : Dir3) (x : P.Cell) : Option (Fin P.states) :=
  match x.2.2 with
  | none => none
  | some q =>
    let a := P.tick q x.1 x.2.1
    if a.2.2 = d then some a.1 else none

/-- Arbitrary left priority totalizes the rule on rows with several heads. -/
private def pick {α : Type} : Option α → Option α → Option α → Option α
  | some q, _, _ => some q
  | none, some q, _ => some q
  | none, none, r => r

private theorem pick_left {α : Type} (q : Option α) : pick q none none = q := by
  cases q <;> rfl

private theorem pick_mid {α : Type} (q : Option α) : pick none q none = q := by
  cases q <;> rfl

def update (l x r : P.Cell) : P.Cell :=
  (x.1, P.writeAt x, pick (P.send .right l) (P.send .stay x) (P.send .left r))

theorem send_line (c : P.Config) (d : Dir3) (i : Int) :
    P.send d (P.line c i) =
      if (P.action c).2.2 = d then (if i = c.pos then some (P.action c).1 else none)
      else none := by
  by_cases h : i = c.pos <;> simp [line, send, action, h]

theorem transition (c : P.Config) (i : Int) :
    P.line (P.next c) i = P.update (P.line c (i - 1)) (P.line c i) (P.line c (i + 1)) := by
  have hw : P.writeAt (P.line c i) =
      (if i = c.pos then (P.action c).2.1 else c.tape i) := by
    by_cases h : i = c.pos <;> simp [writeAt, line, action, h]
  unfold update
  rw [hw, P.send_line, P.send_line, P.send_line]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (if i = move c.pos (P.action c).2.2 then some (P.action c).1 else none) = _
  cases (P.action c).2.2 <;>
    simp [move, pick_left, pick_mid, show i - 1 = c.pos ↔ i = c.pos + 1 by omega,
      show i + 1 = c.pos ↔ i = c.pos - 1 by omega] <;> rfl

def readControl : Option (Fin P.states) → Bool
  | none => false
  | some q => (P.result q).getD false

def machine : Machine P.Config where
  start := P.start
  next := P.next
  readBit := fun c => P.readControl (P.line c 0).2.2

noncomputable def localRule : LocalRule P.Cell where
  states := Finset.univ.toList
  cover := fun q => Finset.mem_toList.mpr (Finset.mem_univ q)
  update := P.update
  seed := fun s => (s, P.seed s, if s = 3 then some P.entry else none)
  readBit := fun x => P.readControl x.2.2

private theorem marker (w : Word) (i : Int) : symbolAt w i = 3 ↔ i = 0 := by
  cases i with
  | negSucc j => simp [symbolAt]
  | ofNat j =>
    cases j with
    | zero => simp [symbolAt]
    | succ j =>
      cases h : w[j]? with
      | none => simp [symbolAt, h]; omega
      | some b => cases b <;> simp [symbolAt, h] <;> omega

/-- Initialization, local transition and origin readout for *every* table. -/
noncomputable def presentation : Presentation P.machine P.localRule where
  line := P.line
  valid := fun _ => True
  start_valid := fun _ => trivial
  next_valid := fun _ _ => trivial
  start_line := by
    intro w i
    change (symbolAt w i, P.seed (symbolAt w i), if i = 0 then some P.entry else none) =
      (symbolAt w i, P.seed (symbolAt w i), if symbolAt w i = 3 then some P.entry else none)
    by_cases hi : i = 0
    · rw [ite_eq_left hi, ite_eq_left ((marker w i).mpr hi)]
    · rw [ite_eq_right hi, ite_eq_right (mt (marker w i).mp hi)]
  transition := fun c _ i => P.transition c i
  read_origin := fun _ _ => rfl

end OneHead

/-- The only machine simulation still required. One table works on every
input and for every halting trace, with no time bound given to the table.
No language, decision predicate, power clock or observation occurs here. -/
def MarkedSweep : Prop :=
  ∀ M : TM 1, ∃ P : OneHead, ∀ (w : Word) (t : Nat) (c : Cfg 1 M.Q),
    M.reachesIn t (M.initCfg w) c → M.halted c →
    ∃ s ≤ 16 * (t + 1) ^ 2,
      (orbit P.next s (P.start w)).pos = 0 ∧
      P.result (orbit P.next s (P.start w)).control = some (decide (c.output.cells 1 = Γ.one))

open scoped Classical

/-- The conditional bridge uses the library's actual P witness, including
its big-O threshold. The second quadratic envelope pays for `MarkedSweep`. -/
theorem captured_of_mem_P_of_sweep (hs : MarkedSweep) {L : Complexity.Language}
    (h : L ∈ Complexity.P) : ∃ k, CapturedAt k (fun w => decide (w ∈ L)) := by
  obtain ⟨d, k, M, T, hdec, htime⟩ := Set.mem_iUnion.mp h
  obtain ⟨M₁, h₁⟩ := M.exists_singleTape_decidesInTime hdec
  obtain ⟨P, hP⟩ := hs M₁
  have hb := NTM.singleTapeSimTime_bigO (k := k) htime
  obtain ⟨e, he, clock⟩ := shifted_clock (NTM.singleTapeSimTime_bigO (k := 0) hb)
  refine ⟨P.localRule.level e, machine_absorption P.presentation he ?_⟩
  intro w
  obtain ⟨c, t, ht, hr, hh, yes, no⟩ := h₁ w
  obtain ⟨s, hs', hpos, hout⟩ := hP w t c hr hh
  refine ⟨s, ?_, P.stopped _ hout, ?_⟩
  · apply Nat.le_trans hs'
    refine Nat.le_trans ?_ (clock w.length)
    change 16 * (t + 1) ^ 2 ≤ 16 * (NTM.singleTapeSimTime k T w.length + w.length + 1) ^ 2
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · change P.readControl (P.line (orbit P.next s (P.start w)) 0).2.2 = decide (w ∈ L)
    have hbit : decide (c.output.cells 1 = Γ.one) = decide (w ∈ L) := by
      by_cases hw : w ∈ L
      · simp [hw, yes hw]
      · simp [hw, no hw]
    simp [OneHead.line, OneHead.readControl, hpos, hout, hbit]

end PNP.ClockBridge
