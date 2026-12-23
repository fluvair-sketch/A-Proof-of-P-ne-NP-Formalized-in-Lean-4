import VLFrontier
import VLSearch

/-!
A genuine unconditional missed input in the charged-gate model,
including adaptive choices represented by a Boolean circuit. The
conclusion is about three actual FP routes once their extracted
candidate bits obey the indicated budget. FP alone does not supply it.
-/
namespace VerifierLift.Dynamic
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Registers VerifierLift.Bank
open VerifierLift.Parity (F Wire Free Built)
variable {m L k q : ℕ} {J V : Type} [AddCommGroup V] [Module F V]

/-- All proposed register bits share one work space. In particular e
can supply every public bit AND every candidate-table coordinate. -/
def FromInputs (e : Bits m → V) (w : J → Bits m → Word) (k : ℕ) :=
  ∃ b ≤ k, ∃ G : List (Wire V), Built b G ∧ ∀ j r i, ∃ out : Wire V,
    Free G out ∧ (out ∘ e) = Search.out (w j) r i

theorem restrict {e : Bits m → V} {w : J → Bits m → Word} (lin : Parity.Aff e)
    (bound : FromInputs e w k) : Search.JointSize w k := by
  obtain ⟨b,le,G,h,all⟩ := bound
  refine ⟨b,le,_,h.pull lin,fun j r i => ?_⟩
  obtain ⟨p,hp,eq⟩ := all j r i
  exact eq ▸ hp.pull lin

def routes (f g h : Route) : Fin 3 → Route
  | 0 => f
  | 1 => g
  | 2 => h

def proposals (f g h : Route) (m : ℕ) (j : Fin 3) (v : Bits m) :=
  Range.pick ((routes f g h j).word (encoded v))

def Access (f g h : Route) (m L k : ℕ) :=
  FromInputs (fun v : Bits m => Hybrid.jointInput L (encoded v)) (proposals f g h m) k

/-- Successful extraction of nontagged witnesses forces actual joint
multiplicative work. The input length bound is polynomial in m. -/
theorem obstruction (hq : 3 ≤ q) (hm : 0 < m) (size : 1024*m^4 ≤ L)
    (f g h : Route) (work : Access f g h m L k) (few : k+12 < m^3) :
    ∃ v : Bits m, v ≠ 0 ∧ (encoded v).length ≤ L ∧ encoded v ∈ ThreeSAT.language ∧
      (∀ j, ¬ ThreeSAT.Witness (encoded v) (proposals f g h m j v)) ∧
      ¬ Discount q f g h (encoded v) := by
  obtain ⟨v,nz,sat,miss⟩ := Search.miss_all
    (restrict (Hybrid.joint_affine m L) work) (by simpa using few)
  refine ⟨v,nz,(lengths hm v).trans size,sat,miss,full_if_missed hq sat ?_⟩
  rintro (one|two|three)
  · exact miss 0 one
  · exact miss 1 two
  · exact miss 2 three

theorem necessary (hq : 3 ≤ q) (hm : 0 < m) (size : 1024*m^4 ≤ L)
    (f g h : Route) (win : ∀ x, Discount q f g h x) (work : Access f g h m L k) :
    m^3 ≤ k+12 := by
  by_contra! small
  obtain ⟨v,_,_,_,_,fail⟩ := obstruction hq hm size f g h work small
  exact fail (win _)

/-- A conditional bridge to the unchanged target. The extra projection
of small cost here is *not* asserted or inferred from polynomial time. -/
theorem transfer_if (hq : 3 ≤ q)
    (extra : ∀ f g h : Route, (∀ x, Discount q f g h x) →
      ∃ m L k, 0 < m ∧ 1024*m^4 ≤ L ∧ Access f g h m L k ∧ k+12 < m^3) :
    PNP.ArithmeticTransfer.SourceTransfer := by
  apply (frontier hq).2.2.mpr
  intro f g h
  by_contra! win
  obtain ⟨m,L,k,hm,size,work,few⟩ := extra f g h win
  exact (not_lt_of_ge (necessary hq hm size f g h win work)) few

end
end VerifierLift.Dynamic
