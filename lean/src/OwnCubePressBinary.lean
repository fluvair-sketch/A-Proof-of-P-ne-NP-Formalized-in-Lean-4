import OwnCubePressCombined
import VLBinaryParity
import NGrowth

/-! An unconditional second-level test. For a rectangle whose actual
paired input separates into a row string and a column string of
fixed sizes, both binary signals have row differences independent
of the column. This simultaneously handles every table and seed. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Shared.Binary
open VerifierLift.Binary (raw active val signal clock tags key first double)
open LivePairs (Query)
open PNP.TriangleSimulation (signature symbolAt radius)

theorem separated_tail {a b : Bits} (eq : a.length=b.length) (w z : Bits) :
    VerifierLift.Binary.active (a++w)+VerifierLift.Binary.active (b++w) = VerifierLift.Binary.active (a++z)+VerifierLift.Binary.active (b++z) := by
  funext i
  cases i with
  | negSucc i => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ i =>
      by_cases within : i<a.length
      · simp only [Pi.add_apply,VerifierLift.Binary.active,symbolAt,List.getElem?_append_left within,
          List.getElem?_append_left (show i<b.length by omega)]
      simp only [Pi.add_apply,VerifierLift.Binary.active,symbolAt,List.getElem?_append_right (not_lt.mp within),
        List.getElem?_append_right (show b.length ≤ i by omega),eq]
      exact (double _).trans (double _).symm

theorem move {a b : Bits} (eq : a.length=b.length) (w z : Bits) (n : ℕ)
    (h : val n (VerifierLift.Binary.active (a++w))=val n (VerifierLift.Binary.active (b++w))) :
    val n (VerifierLift.Binary.active (a++z))=val n (VerifierLift.Binary.active (b++z)) := by
  have same := congrArg (val n) (separated_tail eq w z)
  simp only [val,VerifierLift.Binary.affine] at same
  unfold val at h
  rw [h,double] at same
  exact add_right_cancel (same.symm.trans (double _).symm)

variable {I : Type} (Q : I → I → Query) (A B : I → Bits)
    (words : ∀ i j, raw (Q i j)=A i++B j)
    (rows : ∀ i j, (A i).length=(A j).length)
    (cols : ∀ i j, (B i).length=(B j).length)

include words rows cols in
theorem shift {i h k : I} (d : ℕ)
    (equal : signal (Q i k) d=signal (Q h k) d) (j : I) :
    tags (Q i j) d=tags (Q h j) d := by
  have size : (raw (Q i j)).length=(raw (Q h j)).length := by
    rw [words,words,List.length_append,List.length_append,rows i h]
  unfold tags
  rw [size]
  refine Prod.ext rfl ?_
  change signal (Q i j) d=signal (Q h j) d
  simp only [signal,VerifierLift.Binary.clock,PNP.TriangleSimulation.radius,words,List.length_append,rows i h,cols k j] at equal ⊢
  exact move (rows i h) (B k) (B j) _ equal

def marks (q : Query) := (signal q 1,signal q 2)

include words rows cols in
theorem same_everywhere (head : ∀ i h j, VerifierLift.Binary.first (Q i j)=
    VerifierLift.Binary.first (Q h j)) {i h k : I} (same : marks (Q i k)=marks (Q h k)) :
    ∀ j, signature 2 (raw (Q i j))=signature 2 (raw (Q h j)) := by
  intro j
  apply VerifierLift.Binary.agrees
  exact Prod.ext (head _ _ _) (Prod.ext
    (shift Q A B words rows cols 1 (congrArg Prod.fst same) j)
    (shift Q A B words rows cols 2 (congrArg Prod.snd same) j))

include words rows cols in
theorem collision [Fintype I] (enough : 4<Fintype.card I)
    (head : ∀ i h j, VerifierLift.Binary.first (Q i j)=VerifierLift.Binary.first (Q h j))
    (k : I) :
    ∃ i h, i≠h ∧ ∀ j, signature 2 (raw (Q i j))=signature 2 (raw (Q h j)) := by
  have miss : ¬Function.Injective (fun i => marks (Q i k)) := by
    intro inj
    have le := Fintype.card_le_of_injective _ inj
    change Fintype.card I≤Fintype.card (Fin 2 × Fin 2) at le
    rw [Fintype.card_prod,Fintype.card_fin] at le
    omega
  unfold Function.Injective at miss
  push Not at miss
  obtain ⟨i,h,same,diff⟩ := miss
  exact ⟨i,h,diff,same_everywhere Q A B words rows cols head same⟩
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.separated_tail
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.same_everywhere
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.collision
