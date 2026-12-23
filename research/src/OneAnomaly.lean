import Renewal

/-!
# The single-fiber form of R1 and the Q+/negative-challenge interface

There is no unproved separation in this file. `single` and `one_rule` are
criteria. `from_Q` is a sufficient condition on one particular construction.
No challenge or sign is added to the public pair and no extra circuit budget
is imposed on the candidate algorithm.
-/
namespace OneAnomaly
open LivePairs OnePoint UniversalDirection JointLimit AtPoint Renewal PNP
open PNP.PrefixLanguage (Word Live)
open Complexity.SAT.ThreeSAT (Witness witness_length_le)

/-- A negative challenge system on genuine prefix queries. One challenge
may be an algorithm inspecting a candidate, so its evaluation may depend
on that candidate. Soundness, not completeness, is required here. -/
structure Check where
  Test : Type
  rejects : Query → Test → Word → Bool
  sound : ∀ q h w, Witness q.1 w → q.2 <+: w → rejects q h w = false

def Positive (q : Query) := ∃ w, Witness q.1 w ∧ q.2 <+: w

def Negative (A : Check) (q : Query) :=
  ∃ h, ∀ w : Word, q.2 <+: w → w.length ≤ q.1.length + 1 → A.rejects q h w = true

theorem negative_sound {A : Check} {q : Query} (h : Negative A q) : ¬ yes q := by
  obtain ⟨test,ht⟩ := h
  rintro ⟨w,hw,p⟩
  exact Bool.false_ne_true ((A.sound q test w hw p).symm.trans (ht w p (witness_length_le _ _ hw)))

/-- Keep additional requirements on actual pairs - for instance the same
compiled formula or the same right-hand-side code - in `compatible`. -/
def certified (A : Check) (compatible : Pair → Prop) : Set Pair :=
  {p | compatible p ∧ Positive p.1 ∧ Negative A p.2}

theorem valid (A : Check) (compatible : Pair → Prop) :
    ∀ p ∈ certified A compatible, opp p :=
  fun _ h => ⟨h.2.1,negative_sound h.2.2⟩

/-- It suffices to construct one common point of the *joint* closure, not
an obstruction for every possible formula or for every anomaly template. -/
theorem from_Q (A : Check) (compatible : Pair → Prop) (z : Point)
    (h : (z,z) ∈ closure (both '' certified A compatible)) :
    ArithmeticTransfer.SourceTransfer ∧ Complexity.P ≠ Complexity.NP := by
  have source := enough (valid A compatible) ⟨z,h⟩
  exact ⟨source,ArithmeticTransfer.separation_of_transfer source⟩

/-- The original topological projection. The second side is negative on the
original language; it is not a declaration that a particular witness fails. -/
theorem original_boundary {z : Point} (h : Exceptional z) :
    ∃ a b : Ultrafilter Word, Projection.project a = Projection.project b ∧
      PrefixLanguage.language ∈ a ∧ PrefixLanguage.language ∉ b := by
  obtain ⟨U,paired⟩ := one_coupling.mp (one_point.mpr ⟨z,h⟩)
  exact paired.original

/-- This second route to the standard classes uses the original NP witness
verifier and a single common polynomial-time observation, not a cost cap. -/
theorem separation {z : Point} (h : Exceptional z) : Complexity.P ≠ Complexity.NP :=
  Projection.separation_iff.mpr ⟨PrefixLanguage.language,PrefixLanguage.mem_NP,original_boundary h⟩

/-- A single abnormal *limit* is enough. At every ordinary point an
individual equality test prevents this. -/
theorem single : ArithmeticTransfer.SourceTransfer ↔
    ∃ z : Point, (∀ q, profile q ≠ z) ∧ ¬ LocalAnswer z := by
  rw [one_point]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,fun q eq => ordinary q (eq.symm ▸ hz),(local_obstruction z).mp hz⟩
  · rintro ⟨z,_,h⟩
    exact ⟨z,(local_obstruction z).mpr h⟩

/-- To prove separation by a self-renewing pattern, only a seed and the
local step on the chosen family are needed. A single finite sample alone
is not the premise. -/
theorem one_rule (D : Set Seed.State) (root : Seed.State) (start : root ∈ D)
    (advance : ∀ a ∈ D, ∃ b ∈ D, same (Seed.splitAt a) b.val) :
    ArithmeticTransfer.SourceTransfer ∧ Complexity.P ≠ Complexity.NP := by
  have src : ArithmeticTransfer.SourceTransfer := one_family (D:=D) ⟨⟨root,start⟩,advance⟩
  exact ⟨src,ArithmeticTransfer.separation_of_transfer src⟩
end OneAnomaly
