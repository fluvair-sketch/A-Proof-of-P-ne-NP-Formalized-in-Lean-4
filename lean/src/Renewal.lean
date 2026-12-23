import AtPoint

/-!
# Local extension rather than a proof by enumeration of levels

A family D may impose shared boards, layouts, admissibility or any further
restrictions. Its members are opposite *actual* queries. Only one fixed
family is used. The two endpoints never have to be re-paired externally.
-/
namespace Renewal
open Seed LivePairs OnePoint JointLimit AtPoint PNP

/-- No witness has to survive indefinitely. Replace it when its first
separator appears, with preservation of every prior indistinguishability. -/
def Renewable (D : Set State) : Prop := D.Nonempty ∧ ∀ a ∈ D, ∃ b ∈ D, Beats a b

def pairs (D : Set State) : Set Pair := Subtype.val '' D

theorem sound (D : Set State) (p : Pair) (h : p ∈ pairs D) : opp p := by
  obtain ⟨a,_,rfl⟩ := h
  exact a.property

theorem contact_iff (D : Set State) : Contact (pairs D) ↔ Renewable D := by
  rw [paired_limit]
  constructor
  · intro h
    obtain ⟨_,⟨a,ha,rfl⟩,_⟩ := h 0
    refine ⟨⟨a,ha⟩,?_⟩
    intro u _
    obtain ⟨_,⟨b,hb,rfl⟩,agree⟩ := h (splitAt u)
    exact ⟨b,hb,agree⟩
  · rintro ⟨⟨a,ha⟩,step⟩ k
    have build (i : ℕ) : ∃ b ∈ D, i ≤ splitAt b := by
      induction i with
      | zero => exact ⟨a,ha,Nat.zero_le _⟩
      | succ i ih =>
        obtain ⟨b,hb,h⟩ := ih
        obtain ⟨c,hc,g⟩ := step b hb
        exact ⟨c,hc,Nat.succ_le_of_lt (lt_of_le_of_lt h ((beats_iff b c).mp g))⟩
    obtain ⟨b,hb,h⟩ := build (k+1)
    exact ⟨b.val,⟨b,hb,rfl⟩,(depth b k).mpr h⟩

/-- Either the family reaches one diagonal limit, or *one hardest actual
pair* witnesses a level which splits every admissible pair in the family. -/
theorem hardest {D : Set State} (h : D.Nonempty) :
    ¬ Contact (pairs D) ↔ ∃ a ∈ D, ∀ b ∈ D, ¬ same (splitAt a) b.val := by
  rw [contact_iff]
  constructor
  · intro failed
    by_contra none
    apply failed
    refine ⟨h,fun a ha => ?_⟩
    by_contra stuck
    exact none ⟨a,ha,fun b hb e => stuck ⟨b,hb,e⟩⟩
  · rintro ⟨a,ha,all⟩ ⟨_,grow⟩
    obtain ⟨b,hb,g⟩ := grow a ha
    exact all b hb g

/-- The next move only attacks the *first* successful splitter. It may
change both endpoints. It cannot lose agreement at any previously passed level. -/
theorem retained {a b : State} (h : Beats a b) (j : ℕ) (hj : j ≤ splitAt a) :
    same j b.val := lower hj h

theorem one_family {D : Set State} (h : Renewable D) : ArithmeticTransfer.SourceTransfer :=
  enough (sound D) ((contact_iff D).mpr h)

/-- Extract one observation point and one linear functional at this SAME
point from one local extension rule. -/
theorem consequence {D : Set State} (h : Renewable D) :
    ∃ (z : Point) (U : Ultrafilter Pair), Centered (pairs D) z U ∧
      UniversalDirection.gap (OneDirection.delta U) ∧
      ∀ r : Transfer.Reader,
        OneDirection.delta U (UniversalDirection.truth - UniversalDirection.answer r) = 1 := by
  obtain ⟨z,hz⟩ := (contact_iff D).mpr h
  exact ⟨z,one_point_direction (sound D) hz⟩

theorem one_pattern : ArithmeticTransfer.SourceTransfer ↔ ∃ D, Renewable D := by
  constructor
  · intro src
    refine ⟨Set.univ,(contact_iff _).mp ?_⟩
    apply (paired_limit _).mpr
    intro k
    obtain ⟨p,hp,e⟩ := levels.mp src k
    exact ⟨p,⟨⟨p,hp⟩,Set.mem_univ _,rfl⟩,e⟩
  · exact fun ⟨_,h⟩ => one_family h
end Renewal
