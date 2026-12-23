import Latch

/-! # Replace path-length parity by a signed, equal-time sweep

Two rails run from time 0 to N and back. A horizontal move transports
the register and preserves color. At the far end the register does not
change and the color changes iff it is occupied. Duplicating this path
in reverse gives a closed tour. There is no early exit, even for an
already occupied register. The endpoints are the two copies of time 0.
-/
namespace SignedSweep
open Latch
abbrev Reg := Option ℕ
abbrev Paint := Bool → ℕ → Reg → Bool

def policy (N : ℕ) (hit : ℕ → Bool) (c : Paint) :=
  (∀ b i, i < N → ∀ x, c b (i+1) (gate hit i x) = c b i x) ∧
  ∀ x, c true N x = (c false N x ^^ x.isSome)

def diff (c : Paint) (x : Reg) := c false 0 x ^^ c true 0 x

def mid (N : ℕ) (hit : ℕ → Bool) (x : Reg) := scan hit (List.range N) x

def half (N : ℕ) := 2*N+1

def run (N : ℕ) (hit : ℕ → Bool) (x : Reg) (b : Bool) : Reg × Bool :=
  (scan hit (List.range N).reverse (mid N hit x),b ^^ (mid N hit x).isSome)

theorem restore (N : ℕ) (hit : ℕ → Bool) (x : Reg) (b : Bool) :
    run N hit x b = (x,b ^^ (mid N hit x).isSome) := by
  unfold run mid
  rw [undo]

theorem circle (N : ℕ) (hit : ℕ → Bool) (x : Reg) (b : Bool) :
    run N hit (run N hit x b).1 (run N hit x b).2 = (x,b) := by
  rw [restore,restore]
  simp

inductive Move where
  | visit : ℕ → Move
  | hinge : Move
  deriving DecidableEq

def script (N : ℕ) := (List.range N).map Move.visit ++ [Move.hinge] ++
    (List.range N).reverse.map Move.visit

theorem ticks (N : ℕ) : (script N).length = half N := by
  simp [script,half]; omega

def single (hit : ℕ → Bool) (p : Reg × Bool) : Move → Reg × Bool
  | .visit i => (gate hit i p.1,p.2)
  | .hinge => (p.1,p.2 ^^ p.1.isSome)

theorem march (hit : ℕ → Bool) (slots : List ℕ) (x : Reg) (b : Bool) :
    (slots.map Move.visit).foldl (single hit) (x,b) = (scan hit slots x,b) := by
  induction slots generalizing x with
  | nil => rfl
  | cons i t ih => exact ih (gate hit i x)

theorem execution (N : ℕ) (hit : ℕ → Bool) (x : Reg) (b : Bool) :
    (script N).foldl (single hit) (x,b) = run N hit x b := by
  simp only [script,List.foldl_append,march,List.foldl_cons,List.foldl_nil,single,run,mid]

variable {N : ℕ} {hit : ℕ → Bool} {c : Paint}

theorem transports (h : policy N hit c) (i : ℕ) (le : i ≤ N) (x : Reg) (b : Bool) :
    c b i (mid i hit x) = c b 0 x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold mid
    rw [List.range_succ,scan_snoc,h.1 b i le]
    exact ih (by omega)

theorem unique (h : policy N hit c) (x : Reg) : diff c x = (mid N hit x).isSome := by
  rw [diff,← transports h N le_rfl x false,← transports h N le_rfl x true,h.2]
  simp

theorem forced (h : policy N hit c) : diff c none = true ↔ ∃ i < N, hit i = true := by
  rw [unique h]
  exact detects hit N

/-- Construct a coloring without any counting oracle. The remaining
schedule is used only in the mathematical specification here. -/
def fromHere (N : ℕ) (hit : ℕ → Bool) : Paint := fun b i x =>
  b && (scan hit ((List.range N).drop i) x).isSome

theorem feasible (N : ℕ) (hit : ℕ → Bool) : policy N hit (fromHere N hit) := by
  constructor
  · intro b i lt x
    have step : (List.range N).drop i = i :: (List.range N).drop (i+1) := by
      rw [List.drop_eq_getElem_cons (by simpa using lt),List.getElem_range]
    unfold fromHere
    rw [step];rfl
  · intro x
    simp [fromHere,List.drop_eq_nil_of_le,scan]

theorem first (N : ℕ) (hit : ℕ → Bool) (b : Bool) : fromHere N hit b 0 none =
    (b && (mid N hit none).isSome) := rfl
end SignedSweep
