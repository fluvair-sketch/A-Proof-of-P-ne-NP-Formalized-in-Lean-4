import ReaderSearch

namespace SolverImage

open PNP.PrefixLanguage (Word Live)
open Complexity.SAT.ThreeSAT (Witness witness_length_le)

/-- Padding with `false` preserves every assignment lookup, including the new bit. -/
theorem extend_false {x w : Word} (hw : Witness x w) (room : w.length < x.length + 1) :
    Witness x (w ++ [false]) := by
  obtain ⟨⟨φ, hx, _, heval⟩, hsyntax⟩ := hw
  refine ⟨⟨φ, hx, ?_, ?_⟩, hsyntax⟩
  · rw [List.length_append]
    exact room
  · exact (Complexity.SAT.CNF.eval_append_replicate_false w 1 φ).trans heval

/-- Follow the witness's next bit, or pad it if the prefix is already the whole witness. -/
theorem children {x p : Word} (hp : Live x p) (room : p.length < x.length + 1) :
    Live x (p ++ [false]) ∨ Live x (p ++ [true]) := by
  obtain ⟨w, hw, tail, rfl⟩ := hp
  cases tail with
  | nil =>
    rw [List.append_nil] at hw
    exact Or.inl ⟨_, extend_false hw room, [], List.append_nil _⟩
  | cons b t =>
    have child : Live x (p ++ [b]) := ⟨_, hw, t, List.append_assoc p [b] t⟩
    cases b with
    | false => exact Or.inl child
    | true => exact Or.inr child

/-- A witness has no live child exactly when it reaches the witness length bound. -/
theorem no_children_iff {x w : Word} (hw : Witness x w) :
    (¬ Live x (w ++ [false])) ∧ (¬ Live x (w ++ [true])) ↔ w.length = x.length + 1 := by
  constructor
  · intro h
    apply Nat.le_antisymm (witness_length_le x w hw)
    exact Nat.le_of_not_lt fun room => h.1 ⟨_, extend_false hw room, [], List.append_nil _⟩
  · intro full
    have dead (b : Bool) : ¬ Live x (w ++ [b]) := by
      rintro ⟨u, hu, hp⟩
      have bound := hp.length_le.trans (witness_length_le x u hu)
      rw [List.length_append, full] at bound
      exact Nat.not_succ_le_self _ bound
    exact ⟨dead false, dead true⟩

end SolverImage
