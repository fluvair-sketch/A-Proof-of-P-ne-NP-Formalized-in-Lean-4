import ReaderSearch

/-!
# Backward rules for the witness selected by a reader

A derivation starts at a terminal witness and retraces the search. Moving
back from a one child requires evidence that the zero child was not live.
-/

namespace SolverImage

open PNP.PrefixLanguage (Word Live)
open PNP.Transfer (Reader Correct)
open Complexity.SAT.ThreeSAT (Witness witness_length_le)
open GateSelf.Site (descend descend_correct)

/-- Search from `p` with the remaining witness length as fuel. -/
def pick (r : Reader) (x p : Word) : Word :=
  descend r x (x.length + 1 - p.length) p

private theorem prefix_parent {p w : Word} {b : Bool} (h : p ++ [b] <+: w) : p <+: w := by
  obtain ⟨t, ht⟩ := h
  exact ⟨[b] ++ t, (List.append_assoc p [b] t).symm.trans ht⟩

theorem extends_pick (r : Reader) (x p : Word) : p <+: pick r x p := by
  unfold pick
  generalize x.length + 1 - p.length = fuel
  induction fuel generalizing p with
  | zero => exact ⟨[], List.append_nil p⟩
  | succ fuel ih =>
    rw [descend]
    split
    · exact prefix_parent (ih (p ++ [false]))
    · split
      · exact prefix_parent (ih (p ++ [true]))
      · exact ⟨[], List.append_nil p⟩

theorem pick_ok {r : Reader} (hr : Correct r) {x p : Word} (hp : Live x p) :
    Witness x (pick r x p) :=
  descend_correct hr x (x.length + 1 - p.length) p hp (by omega)

/-- The reader-independent rules for returning `w` from a given prefix. -/
inductive Back (x w : Word) : Word → Prop where
  | stop (ok : Witness x w) (end0 : ¬ Live x (w ++ [false]))
      (end1 : ¬ Live x (w ++ [true])) : Back x w w
  | zero {p : Word} (tail : Back x w (p ++ [false])) : Back x w p
  | one {p : Word} (tail : Back x w (p ++ [true]))
      (dead : ¬ Live x (p ++ [false])) : Back x w p

private theorem Back.certificate {x w p : Word} (h : Back x w p) :
    Witness x w ∧ p <+: w := by
  induction h with
  | stop ok _ _ => exact ⟨ok, [], List.append_nil w⟩
  | zero _ ih => exact ⟨ih.1, prefix_parent ih.2⟩
  | one _ _ ih => exact ⟨ih.1, prefix_parent ih.2⟩

theorem Back.live {x w p : Word} (h : Back x w p) : Live x p :=
  ⟨w, h.certificate⟩

theorem Back.prefix_of {x w p : Word} (h : Back x w p) : p <+: w :=
  h.certificate.2

/-- The first point of disagreement would make a child both live and dead. -/
private theorem Back.unique_result {x w p : Word} (h : Back x w p) :
    ∀ {v : Word}, Back x v p → w = v := by
  induction h with
  | stop _ end0 end1 =>
    intro v hv
    cases hv with
    | stop => rfl
    | zero t => exact (end0 t.live).elim
    | one t _ => exact (end1 t.live).elim
  | zero t ih =>
    intro v hv
    cases hv with
    | stop _ end0 _ => exact (end0 t.live).elim
    | zero u => exact ih u
    | one _ dead => exact (dead t.live).elim
  | one t dead ih =>
    intro v hv
    cases hv with
    | stop _ _ end1 => exact (end1 t.live).elim
    | zero u => exact (dead u.live).elim
    | one u _ => exact ih u

private theorem back_descend {r : Reader} (hr : Correct r) (x : Word) (fuel : ℕ) (p : Word)
    (hp : Live x p) (room : x.length + 1 ≤ p.length + fuel) :
    Back x (descend r x fuel p) p := by
  induction fuel generalizing p with
  | zero =>
    -- With no fuel left, even a single extra bit exceeds the witness bound.
    have dead (b : Bool) : ¬ Live x (p ++ [b]) := by
      rintro ⟨w, hw, t, eq⟩
      have bound := witness_length_le x w hw
      have len := congrArg List.length eq
      rw [List.length_append, List.length_append] at len
      change p.length + 1 + t.length = w.length at len
      omega
    have ok : Witness x p := descend_correct hr x 0 p hp room
    exact Back.stop ok (dead false) (dead true)
  | succ fuel ih =>
    have step (b : Bool) (hb : r.answers x (p ++ [b]) = true) :
        Back x (descend r x fuel (p ++ [b])) (p ++ [b]) := by
      refine ih _ ((hr _ _).mp hb) ?_
      rw [List.length_append]
      change x.length + 1 ≤ p.length + 1 + fuel
      omega
    rw [descend]
    split
    · rename_i h0
      exact Back.zero (step false h0)
    · rename_i h0
      have dead0 : ¬ Live x (p ++ [false]) := fun h => h0 ((hr _ _).mpr h)
      split
      · rename_i h1
        exact Back.one (step true h1) dead0
      · rename_i h1
        have ok := descend_correct hr x (fuel + 1) p hp room
        rw [descend, ite_eq_right h0, ite_eq_right h1] at ok
        exact Back.stop ok dead0 (fun h => h1 ((hr _ _).mpr h))

theorem back_iff {r : Reader} (hr : Correct r) (x w p : Word) :
    Back x w p ↔ Live x p ∧ pick r x p = w := by
  have run (hp : Live x p) : Back x (pick r x p) p :=
    back_descend hr x (x.length + 1 - p.length) p hp (by omega)
  constructor
  · intro h
    exact ⟨h.live, (run h.live).unique_result h⟩
  · rintro ⟨hp, rfl⟩
    exact run hp

end SolverImage
