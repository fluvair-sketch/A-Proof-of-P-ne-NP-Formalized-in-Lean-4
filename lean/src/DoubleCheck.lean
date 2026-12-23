import SelfClock

/-! # Two reads of the very same pool remove the fixed-proposal assumption

First drive on a positive reading. If the first reading was zero, try the
next proposal and verify it. On the EXACT SAME controls drive once more
on a negative reading. No acceptance bit is ever negated in the ledger.
The second contact word uses the opposite order convention. -/
namespace DoubleCheck
open SelfClock

def update (s : State) (l : Bool) := s.2 || (!(flag s.2 s.1) && l)

def command (s : State) (l : Bool) :=
  flag s.2 s.1 ^^ !(flag (update s l) s.1)

def turn (s : State) (l : Bool) : State := (move (command s l) s.1,update s l)

theorem persists (s : State) (l : Bool) : s.2=true → update s l=true := by
  intro e;unfold update;rw [e];rfl

theorem reads : ∀ (s : State) (l : Bool),
    command s l = false ↔ s.2=false ∧ update s l=true := by decide

theorem no_gain (s : State) (l : Bool) (e : update s l=s.2) :
    turn s l = (tick true s.1,s.2) := by
  have a : command s l=true := by
    rw [command,e];cases flag s.2 s.1 <;> rfl
  simp [turn,a,e,tick,flag]

theorem preserve_distance : ∀ (x y : Four), diff (tick true x) (tick true y) = diff x y := by decide

theorem one_flip : ∀ x : Four, diff (move false x) (tick true x)=1 := by decide

def relation (k : Bool) (s : State) (x : Four) :=
  (s.2=k ∧ s.1=x) ∨ (k=false ∧ s.2=true ∧ diff s.1 x=1)

theorem keep {k : Bool} {s : State} {x : Four} (h : relation k s x) (l : Bool) :
    relation k (turn s l) (tick true x) := by
  rcases h with ⟨before,matchX⟩|⟨start,after,d⟩
  · by_cases a : update s l=s.2
    · rw [no_gain s l a,matchX];exact Or.inl ⟨before,rfl⟩
    · have different : s.2=false ∧ update s l=true :=
        (by decide : ∀ a b : Bool, (a=true → b=true) → b≠a → a=false ∧ b=true)
          _ _ (persists s l) a
      refine Or.inr ⟨before.symm.trans different.1,different.2,?_⟩
      change diff (move (command s l) s.1) _=1
      rw [(reads s l).mpr different,matchX,one_flip]
  · rw [no_gain s l ((persists s l after).trans after.symm)]
    exact Or.inr ⟨start,after,(preserve_distance _ _).trans d⟩

theorem trace {k : Bool} {s : State} {x : Four} (h : relation k s x) (w : List Bool) :
    relation k (w.foldl turn s) ((tick true)^[w.length] x) := by
  induction w generalizing s x with
  | nil => exact h
  | cons l w ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    exact ih (keep h l)

/-- Every realized acceptance schedule is allowed. No column of future
answers has to be supplied to the actual program. -/
theorem exact_lap (w : List Bool) (m : ℕ) (len : w.length=8*m) (s : State) :
    let endState := w.foldl turn s
    (endState.2=s.2 ∧ endState.1=s.1) ∨ (s.2=false ∧ endState.2=true ∧ diff endState.1 s.1=1) := by
  have e := trace (k:=s.2) (s:=s) (x:=s.1) (Or.inl ⟨rfl,rfl⟩) w
  rw [len,mult (tick true) 8 eight] at e
  exact e

set_option maxRecDepth 4000 in
theorem prompt : ∀ x : Four, ∃ t : Fin 8, flag false ((tick true)^[t.val] x)=false := by decide

set_option maxRecDepth 4000 in
theorem sharp : ∀ t : Fin 7, flag false ((tick true)^[t.val] (false,false,true,false))=true := by decide
end DoubleCheck
