import SelfSearch
import PNP.ArithmeticTransfer

/-!
# From one prefix reader to queries at a specified gate

The compiler is an input. Its instances concern the bypass of this very
site and the original relation. The reader is fixed before the circuit,
site, relation or compiler is chosen. A counterexample query can make many
prefix calls; no implementation cost or self-simulation bound is assumed.
-/
namespace GateSelf.Site

open PNP.PrefixLanguage (Word Live)
open PNP.Transfer (Reader Correct)
open Complexity.SAT.ThreeSAT (Witness witness_length_le)

variable {n o k : ℕ}

/-- A witness-preserving encoding of the counterexample question. Completeness
requires some witness, not that decoding it reproduce the given failure. -/
structure EncodedQuery (s : Site n o k) (R : Vec n → Vec o → Prop) where
  encode : Wire k → List Bool
  decode : Wire k → List Bool → Vec n
  sound : ∀ a w, Witness (encode a) w → s.Fails R a (decode a w)
  complete : ∀ a x, s.Fails R a x → ∃ w, Witness (encode a) w

/-- Called on a live prefix. Try zero first, then one. A live prefix with
neither child live needs no further bits or separate witness test. -/
def descend (r : Reader) (z : Word) : ℕ → Word → Word
  | 0, p => p
  | fuel + 1, p =>
    if r.answers z (p ++ [false]) = true then descend r z fuel (p ++ [false])
    else if r.answers z (p ++ [true]) = true then descend r z fuel (p ++ [true])
    else p

private theorem live_split {z p : Word} (hp : Live z p) :
    Witness z p ∨ (p.length < z.length + 1 ∧ ∃ b : Bool, Live z (p ++ [b])) := by
  obtain ⟨w, hw, tail, eq⟩ := hp
  cases tail with
  | nil =>
    rw [List.append_nil] at eq
    exact Or.inl (eq.symm ▸ hw)
  | cons b tail =>
    have bound := witness_length_le z w hw
    have len := congrArg List.length eq
    rw [List.length_append, List.length_cons] at len
    exact Or.inr ⟨by omega, b, w, hw, tail, by rw [List.append_assoc]; exact eq⟩

theorem descend_correct {r : Reader} (hr : Correct r) (z : Word) (fuel : ℕ) (p : Word)
    (hp : Live z p) (room : z.length + 1 ≤ p.length + fuel) :
    Witness z (descend r z fuel p) := by
  induction fuel generalizing p with
  | zero =>
    exact (live_split hp).resolve_right (fun h => Nat.not_lt_of_ge room h.1)
  | succ fuel ih =>
    have step (b : Bool) (hb : r.answers z (p ++ [b]) = true) :
        Witness z (descend r z fuel (p ++ [b])) := by
      refine ih _ ((hr _ _).mp hb) ?_
      rw [List.length_append]
      change z.length + 1 ≤ p.length + 1 + fuel
      omega
    rw [descend]
    split
    · rename_i h0
      exact step false h0
    · rename_i h0
      split
      · rename_i h1
        exact step true h1
      · rename_i h1
        apply (live_split hp).resolve_right
        rintro ⟨_, b, hb⟩
        cases b with
        | false => exact h0 ((hr _ _).mpr hb)
        | true => exact h1 ((hr _ _).mpr hb)

/-- The empty-prefix query determines whether to start descending. -/
def recover (r : Reader) (z : Word) : Option Word :=
  if r.answers z [] = true then some (descend r z (z.length + 1) []) else none

theorem recover_sound {r : Reader} (hr : Correct r) {z w : Word}
    (hw : recover r z = some w) : Witness z w := by
  unfold recover at hw
  split at hw
  · rename_i h
    rw [← Option.some.inj hw]
    exact descend_correct hr z _ [] ((hr z []).mp h) (by simp)
  · contradiction

theorem recover_complete {r : Reader} (hr : Correct r) {z : Word}
    (sat : ∃ v, Witness z v) : ∃ w, recover r z = some w ∧ Witness z w := by
  obtain ⟨v, hv⟩ := sat
  have live : Live z [] := ⟨v, hv, v, rfl⟩
  have hw : recover r z = some (descend r z (z.length + 1) []) := by
    rw [recover, ite_eq_left ((hr z []).mpr live)]
  exact ⟨_, hw, recover_sound hr hw⟩

namespace EncodedQuery
variable {s : Site n o k} {R : Vec n → Vec o → Prop} (E : s.EncodedQuery R)

def ask (r : Reader) (a : Wire k) : Option (Vec n) :=
  (recover r (E.encode a)).map (E.decode a)

/-- Every answer is obtained by the same reader and the supplied decoder. -/
def toFailureQuery {r : Reader} (hr : Correct r) : s.FailureQuery R where
  ask := E.ask r
  sound := by
    intro a x hx
    cases hw : recover r (E.encode a) with
    | none => simp [ask, hw] at hx
    | some w =>
      have eq : E.decode a w = x := by simpa [ask, hw] using hx
      rw [← eq]
      exact E.sound a w (recover_sound hr hw)
  clear := by
    intro a ha x hx
    obtain ⟨w, hw, _⟩ := recover_complete hr (E.complete a x hx)
    simp [ask, hw] at ha

end EncodedQuery

theorem reader_of_collapse (he : Complexity.P = Complexity.NP) : ∃ r : Reader, Correct r :=
  PNP.Weaving.supply_iff_reader.mp (PNP.ArithmeticTransfer.supply_of_collapse he)

/-- All encoded bypass questions, at every designated site, share one reader.
No existence of a compiler is inferred from the collapse. -/
theorem queries_of_collapse (he : Complexity.P = Complexity.NP) :
    ∃ r : Reader, Correct r ∧
      ∀ {n o k : ℕ} (C : Net o n) (s : Site n o k), s.original = C →
        ∀ (R : Vec n → Vec o → Prop) (E : s.EncodedQuery R),
          ∃ q : s.FailureQuery R, q.ask = E.ask r := by
  obtain ⟨r, hr⟩ := reader_of_collapse he
  refine ⟨r, hr, ?_⟩
  rintro n o k C s rfl R E
  exact ⟨E.toFailureQuery hr, rfl⟩

end GateSelf.Site
