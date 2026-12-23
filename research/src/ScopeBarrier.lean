import ScopeFactor
import LapClosure

/-! Quantify over arbitrary word compressors, decoders, and continuous maps chosen by the prover. The existence of a continuous identity up to homotopy fails for every legal P product on one fixed yes instance, even without a time bound. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

open Chambers.Geo (cube)
open Geo (through)
open Elevator.Middle (asks)
open Shore.Duo (word three yes)
open scoped ContinuousMap

def enters (C : W → W) :=
  ∀ x, (∃ y, C x = Overall.compress y) ∧ (asks (C x) ↔ x∈ThreeSAT.language)
def keeps (C R : W → W) :=
  ∀ x, R (C x)∈ThreeSAT.Syntax.language ∧ C (R (C x))=C x ∧
    same (source (R (C x))) (source x)
def emit (d : Bool) (z : W) := (reverse d z).encode

theorem enters_here : enters compress :=
  fun x => ⟨⟨_,rfl⟩,problem x⟩
theorem keeps_here (d : Bool) : keeps compress (emit d) := by
  intro x
  refine ⟨(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (type_reverse d _),replay x d,?_⟩
  rw [emit,decoded_input (type_reverse _ _)]
  exact fun a => (reverses _ _ a).trans (restored x a)
theorem flat_for_all {C : W → W} (h : enters C) (v : x∈ThreeSAT.language) :
    ContractibleSpace ↥(cube (Overall.base (C x))) := by
  obtain ⟨⟨y,e⟩,g⟩ := h x
  rw [e] at g ⊢
  exact Geo.contracts ((Overall.viable _).mpr ((Overall.verdict _).mp (g.mpr v)))
def pointwise (C : W → W) (x : W) :=
  through ↥(cube (source x)) ↥(cube (Overall.base (C x)))
theorem impossible_here {C : W → W} (t : enters C) : ¬pointwise C (word true) :=
  mt (Geo.criterion (S:=cube (source (word true))) (flat_for_all t (yes true))).mp
    (mt (Geo.tracks_iff (yes true)).mpr Geo.mismatch.1)
theorem all_lifts {C : W → W} (t : enters C) (v : x∈ThreeSAT.language) :
    pointwise C x ↔ ContractibleSpace ↥(cube (source x)) :=
  Geo.criterion (flat_for_all t v)

theorem equally_hard :
    (∃ C∈FP, ∃ R∈FP, enters C ∧ keeps C R) ↔ P=NP := by
  constructor
  · rintro ⟨C,f,_,_,g,_⟩
    have r : ThreeSAT.language ≤ₚ Elevator.Middle.language := ⟨_,f,fun x => (g x).2.symm⟩
    exact ThreeSAT.NPHard_language.P_eq_NP_of_mem_P (r.mem_P Elevator.Middle.in_P)
  exact fun e => ⟨compress,cost.mpr e,emit false,both_fp _,enters_here,keeps_here _⟩

def requirement :=
  ∀ C∈FP, ∀ R∈FP, enters C → keeps C R → pointwise C (word true)
theorem strength : requirement ↔ PNP.ArithmeticTransfer.SourceTransfer := by
  rw [BarrierRoundTrip.Positive.Lap.r1_strength,Ne,←equally_hard]
  constructor
  · rintro k ⟨C,u,R,v,w,b⟩
    exact impossible_here w (k C u R v w b)
  exact fun k C u R v w b => (k ⟨C,u,R,v,w,b⟩).elim

theorem collision :
    NPComplete ThreeSAT.language ∧ Elevator.Middle.language∈P ∧
    (∀ d, emit d∈FP ∧ keeps compress (emit d)) ∧
    enters compress ∧ ¬pointwise compress (word true) ∧
    (∀ C, enters C → ¬pointwise C (word true)) ∧
    (compress∈FP ↔ P=NP) ∧ (requirement ↔ PNP.ArithmeticTransfer.SourceTransfer) :=
  ⟨ThreeSAT.NPComplete_language,Elevator.Middle.in_P,fun d => ⟨both_fp d,keeps_here d⟩,
    enters_here,impossible_here enters_here,fun _ h => impossible_here h,cost,strength⟩

end
end KnotRoundTrip.Next.Scope
