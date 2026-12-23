import PNP.SweepTrack
import Mathlib.Tactic.DeriveFintype

/-!
A single-head excursion. A job inspects a designated lane, possibly writes
and moves that head, deposits exactly one flag, and rewinds. A read job uses
the *same* mechanism (no write, stationary move). No search limit is an
argument of the transition table. The bounds below count physical ticks.
-/
namespace PNP.Sweep
open Complexity PNP.TriangleSimulation

inductive Phase (J : Type) where
  | seek (j : Option J)
  | putFlag (l : Lane) (next : Option J)
  | rewind (next : Option J)
  | fetch
  | stop (b : Bool)
  deriving Fintype

structure Plan (J : Type) where
  start : Option J
  lane : J → Lane
  write : J → Option Γ
  dir : J → Dir3
  cont : J → Γ → Option J

/-- The input track is initialized directly from the permanent word labels.
Other tracks are blank away from the origin. All three flags start at zero. -/
def initCell (s : Fin 5) (l : Lane) : Γ × Bool :=
  if s = 3 then (.start, true) else
  (if l = 0 then (if s = 0 then .zero else if s = 1 then .one else .blank) else .blank,
    false)

variable {J : Type}

def op (P : Plan J) : Phase J → Bool → Cell → Phase J × Cell × Dir3
  | .seek none, _, c => (.fetch, c, .right)
  | .fetch, _, c => (.stop (decide ((c 2).1 = Γ.one)), c, .left)
  | .stop b, _, c => (.stop b, c, .stay)
  | .seek (some j), z, c =>
    let l := P.lane j
    if (c l).2 then
      (.putFlag l (P.cont j (c l).1), erase c l z (P.write j), P.dir j)
    else (.seek (some j), c, .right)
  | .putFlag l next, _, c => (.rewind next, deposit c l, .stay)
  | .rewind next, z, c =>
    if z then (.seek next, c, .stay) else (.rewind next, c, .left)

def machine (P : Plan J) : Controller (Phase J) Cell where
  entry := .seek P.start
  seed := initCell
  d := op P
  result := fun p => match p with
    | .stop b => some b
    | _ => none

abbrev atOrigin (next : Option J) (ts : Tracks) : Frame (Phase J) Cell :=
  ⟨.seek next, 0, pack ts⟩

private theorem keep (a : ℕ → Cell) (i : ℕ) : Function.update a i (a i) = a := by
  funext j
  by_cases h : j = i <;> simp [h]

private theorem seek_tick (P : Plan J) (j : J) (ts : Tracks) (i : ℕ)
    (hi : i ≠ (ts (P.lane j)).head) :
    advance (machine P) ⟨.seek (some j), i, pack ts⟩ =
      ⟨.seek (some j), i+1, pack ts⟩ := by
  have hh : (pack ts i (P.lane j)).2 = false := by simp [pack, hi]
  simp only [advance, machine, op, hh, Bool.false_eq_true,
    ite_false, motion, keep]

private theorem scan (P : Plan J) (j : J) (ts : Tracks) (i : ℕ)
    (hi : i ≤ (ts (P.lane j)).head) :
    orbit (advance (machine P)) i (atOrigin (some j) ts) =
      ⟨.seek (some j), i, pack ts⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [orbit_add _ i 1, ih (by omega)]
    exact seek_tick P j ts i (by omega)

private theorem rewind (P : Plan J) (next : Option J) (ts : Tracks) (i : ℕ) :
    orbit (advance (machine P)) (i+1) ⟨.rewind next, i, pack ts⟩ = atOrigin next ts := by
  induction i with
  | zero => simp [orbit, advance, machine, op, motion, atOrigin]
  | succ i ih =>
    have he : advance (machine P) ⟨.rewind next, i+1, pack ts⟩ =
        ⟨.rewind next, i, pack ts⟩ := by simp [advance,machine,op,motion]
    rw [orbit, he]
    exact ih

private theorem read_tick (P : Plan J) (j : J) (ts : Tracks) :
    let l := P.lane j
    let i := (ts l).head
    advance (machine P) ⟨.seek (some j), i, pack ts⟩ =
      ⟨.putFlag l (P.cont j (ts l).read), motion i (P.dir j), erased ts l (P.write j)⟩ := by
  dsimp only
  have hh : (pack ts (ts (P.lane j)).head (P.lane j)).2 = true := by simp [pack]
  simp only [advance, machine, op, hh, ite_true, erased]
  rfl

private theorem put_tick (P : Plan J) (l : Lane) (w : Option Γ) (d : Dir3)
    (next : Option J) (ts : Tracks) :
    let i := motion (ts l).head d
    advance (machine P) ⟨.putFlag l next, i, erased ts l w⟩ =
      ⟨.rewind next, i, pack (edited ts l w d)⟩ := by
  dsimp only
  exact congrArg (Frame.mk (Phase.rewind next) (motion (ts l).head d))
    (deposit_erased ts l w d)

/-- An excursion does not change the other two tracks. Its continuation is
computed from the *old* scanned symbol. -/
theorem excursion (P : Plan J) (j : J) (ts : Tracks) {k : ℕ}
    (hk : (ts (P.lane j)).head ≤ k) :
    ∃ u ≤ 2*k+4, orbit (advance (machine P)) u (atOrigin (some j) ts) =
      atOrigin (P.cont j (ts (P.lane j)).read)
        (edited ts (P.lane j) (P.write j) (P.dir j)) := by
  let i := (ts (P.lane j)).head
  let r := motion i (P.dir j)
  have hr : r ≤ i+1 := by unfold r; cases P.dir j <;> simp [motion]; omega
  have hi : i ≤ k := hk
  refine ⟨i + (1 + (1 + (r+1))), by omega, ?_⟩
  rw [orbit_add, scan P j ts i (Nat.le_refl i), orbit_add _ 1, orbit_add _ 1]
  have ht := read_tick P j ts
  dsimp only at ht
  change orbit (advance (machine P)) (r+1) (advance (machine P)
    (advance (machine P) ⟨.seek (some j), i, pack ts⟩)) = _
  rw [ht, put_tick P (P.lane j) (P.write j) (P.dir j)]
  exact rewind P _ _ r

/-- At halt there is no more tape simulation: two physical ticks inspect
output cell one and bring its answer back to the origin. -/
theorem final_read (P : Plan J) (ts : Tracks) :
    (orbit (advance (machine P)) 2 (atOrigin none ts)).pos = 0 ∧
    (machine P).result (orbit (advance (machine P)) 2 (atOrigin none ts)).q =
      some (decide ((ts 2).cells 1 = Γ.one)) := by
  have he : advance (machine P) (atOrigin none ts) = ⟨.fetch,1,pack ts⟩ := by
    simp only [advance,machine,op,motion,keep]
  simp only [orbit, he]
  exact ⟨rfl,rfl⟩

end PNP.Sweep
