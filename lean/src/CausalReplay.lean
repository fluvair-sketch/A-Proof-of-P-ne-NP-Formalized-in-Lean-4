import TwoCopies

/-! # One adaptive rule, two initial words, the same entire public history

The observer sees the complete prescribed current screen, may keep the
entire past and may use the fixed published formula. The theorem does
not quantify over arbitrary probes of the private certificate itself.
-/
namespace CausalReplay
open Rectangle TwinSheet Geometry JointMove TwoCopies FourStroke

abbrev Strategy := List (Screen × Command) → Screen → Command

def execute (F : Strategy) (P : Pairing) : ℕ → List (Screen × Command) × Pairing
  | 0 => ([],P)
  | n+1 =>
    let z := execute F P n
    let v := view z.2
    let a := F z.1 v
    (z.1 ++ [(v,a)], JointMove.move z.2 a)

theorem parallel (F : Strategy) (P : Pairing) (n : ℕ) :
    execute F (mate P) n = ((execute F P n).1, mate (execute F P n).2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute,ih,snapshot,commute]

theorem record (F : Strategy) (P : Pairing) (n : ℕ) :
    (execute F P n).2 = walk P ((execute F P n).1.map Prod.snd) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [execute,List.map_append,chain,List.map_cons,List.map_nil]
    exact congrArg (fun t => JointMove.move t _) ih

theorem future (F : Strategy) (P : Pairing) {i j : ℕ} (le : i ≤ j) :
    ∃ w : List Command, (execute F P j).2 = walk (execute F P i).2 w ∧
      (execute F P j).1.map Prod.snd = (execute F P i).1.map Prod.snd ++ w := by
  induction le with
  | refl => exact ⟨[],rfl,(List.append_nil _).symm⟩
  | @step j _ ih =>
    obtain ⟨w,h,g⟩ := ih
    let a := F (execute F P j).1 (view (execute F P j).2)
    refine ⟨w ++ [a],?_,?_⟩
    · rw [chain]
      exact congrArg (fun t => JointMove.move t a) h
    · simp only [execute,List.map_append,List.map_cons,List.map_nil,g,List.append_assoc];rfl

/-- Every fixed differential port can be checked directly at any later
stage. Raw time-i readings are recovered from the final word and the
intervening COMMANDS alone, with no need for a saved list of replies. -/
theorem faithful (F : Strategy) (P : Pairing) {i j : ℕ} (le : i ≤ j) :
    (∀ e, showAt (execute F P j).2 e = showAt (execute F P i).2 e) ∧
    let w := ((execute F P j).1.map Prod.snd).drop i
    walk (execute F P j).2 w.reverse = (execute F P i).2 := by
  obtain ⟨w,h,g⟩ := future F P le
  have len (n : ℕ) : (execute F P n).1.length = n := by
    induction n with
    | zero => rfl
    | succ k ih => simp [execute,ih]
  have tail (l : List Command) (e : l.length=i) : (l++w).drop i = w := by
    rw [← e,List.drop_left]
  refine ⟨fun e => by rw [h,all_old],?_⟩
  dsimp only
  rw [g,tail _ (by simp [len]),h,rewind]

/-- In the two executions no step is skipped and the current lifts have
opposite page labels, irrespective of the branching logic in F. -/
theorem permanent (F : Strategy) (P : Pairing) (n : ℕ) :
    (execute F (mate P) n).1 = (execute F P n).1 ∧
    view (execute F (mate P) n).2 = view (execute F P n).2 ∧
    bit (execute F (mate P) n).2 = !bit (execute F P n).2 := by
  rw [parallel];exact ⟨rfl,snapshot _,toggle _⟩

/-- More than an exhibited pair: the full visible record at time n has
exactly two possible original states, even against adaptive choices. -/
theorem only_two (F : Strategy) (n : ℕ) (P Q : Pairing) :
    ((execute F P n).1 = (execute F Q n).1 ∧
       view (execute F P n).2 = view (execute F Q n).2) ↔ (Q=P ∨ Q=mate P) := by
  constructor
  · rintro ⟨log,now⟩
    cases n with
    | zero => exact fiber.mp now
    | succ n =>
      obtain ⟨w,h,g⟩ := future F P (show 0 ≤ n+1 by omega)
      have p : walk (execute F P (n+1)).2 w.reverse = P := by rw [h,rewind];rfl
      have q : walk (execute F Q (n+1)).2 w.reverse = Q := by
        rw [record,← log,g]
        exact rewind _ _
      rcases fiber.mp now with eq|eq
      · left;rw [← q,eq,p]
      · right
        have comm (t : List Command) (Z : Pairing) : walk (mate Z) t = mate (walk Z t) := by
          induction t generalizing Z with
          | nil => rfl
          | cons a t ih =>
            change walk (JointMove.move (mate Z) a) t = _
            rw [commute];exact ih _
        rw [← q,eq,comm,p]
  · rintro (rfl|rfl)
    · exact ⟨rfl,rfl⟩
    · rw [parallel];exact ⟨rfl,(snapshot _).symm⟩
end CausalReplay
