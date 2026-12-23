import PickRestrict
import CapResult
import WholeResult

/-! A full P board supplies all the data for both candidates.
For fixed z their original Q packet and the set of legal time
frames coincide. Neither printer receives an old source formula. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF}

open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped ContinuousMap
variable {s c z : Bits} {a b : TotalAssignment} {p q : Space}

open Overall (compress)
open Overall.Fold (display trigger)
open Overall.Fold.Leaf (canonical)
def unsealed (z : Bits) := Overall.Expand.emit true z
def cap (z : Bits) := Overall.Cap.emit true z
def size (z : Bits) := (unsealed z).length
def spot (z : Bits) (q : Space) : Set Space := {p | display z p=q}
def tests (z s c : Bits) (q : Space) := over (size z) s c (spot z q)
def critical (z s c : Bits) := ∃! q, anomaly (tests z s c q)

theorem panel_length (z : Bits) : (cap z).length=size z := (Overall.Cap.paired_data true z).1
theorem program :
    (fun z => point (unsealed z))∈FP ∧ (fun z => point (cap z))∈FP ∧
    (∀ x, compress (unsealed (compress x))=compress x ∧ compress (cap (compress x))=compress x) ∧
    (∀ z, pairFst (point (cap z))=pairFst (point (unsealed z))) := by
  have u := mem_FP_comp (Overall.Expand.fast true) packed
  have v := mem_FP_comp (Overall.Cap.fast true) packed
  refine ⟨u,v,fun x => ⟨Overall.Expand.fixed_point _ _,Overall.Cap.reentry _ _⟩,fun z => ?_⟩
  rw [point,point,pairFst_pair,pairFst_pair,panel_length];rfl

theorem where_at (e : shell (size z) s) (q : Space) :
    anomaly (tests z s (candidate (unsealed z)) q) ↔ Overall.Cap.exceptional z q :=
  reflected e (Overall.Expand.shape true z) (spot z q)
theorem filled_at (e : shell (size z) s) (q : Space) :
    anomaly (tests z s (candidate (cap z)) q) ↔ anomaly (Overall.Cap.fiber true z q) := by
  rw [tests,←panel_length]
  rw [←panel_length] at e
  exact reflected e (Overall.Cap.typed true z) (spot z q)

theorem position (l : canonical z) (e : shell (size z) s) :
    critical z s (candidate (unsealed z)) ↔ trigger z := by
  simp_rw [critical,where_at e]
  exact Overall.Cap.anomaly ((Overall.Fold.Leaf.canonical_iff z).mp l).1

theorem collapse (e : shell (size z) s) (q : Space) (g : q∈Overall.Cap.box z) :
    ContractibleSpace ↥(tests z s (candidate (cap z)) q) := by
  rw [tests,←panel_length]
  rw [←panel_length] at e
  exact (restrict e (Overall.Cap.typed true z) (spot z q)).contractibleSpace_iff.mpr
    (Overall.Cap.single g true)

theorem unbroken (l : canonical z) (e : shell (size z) s) :
    (¬ContractibleSpace (Times (size z) s (candidate (unsealed z))) ↔ trigger z) ∧
    ContractibleSpace (Times (size z) s (candidate (cap z))) := by
  have v := l.2.2.1
  constructor
  · exact (not_congr (geometry e (Overall.Expand.shape true z)).contractibleSpace_iff).trans
      (Overall.Cap.unfilled ((Overall.Fold.Leaf.canonical_iff z).mp l).1 v)
  rw [←panel_length] at e ⊢
  exact (geometry e (Overall.Cap.typed true z)).contractibleSpace_iff.mpr
    (Overall.Cap.contract v true)

theorem both_bad (l : canonical z) :
    fit (size z) (candidate (unsealed z)) ∧ ¬honest (size z) (candidate (unsealed z)) ∧
    fit (size z) (candidate (cap z)) ∧ ¬honest (size z) (candidate (cap z)) := by
  have x := (Overall.Expand.truth z true).mpr l.2.2.1
  have y := (Overall.Cap.truth true z).mpr l.2.2.1
  have u := handles (Overall.Expand.shape true z)
  have v := handles (Overall.Cap.typed true z)
  refine ⟨u.1,fun h => u.2.1.mp h ((ThreeSAT.encode_mem_language_iff _).mp x).2,?_⟩
  rw [←panel_length]
  exact ⟨v.1,fun h => v.2.1.mp h ((ThreeSAT.encode_mem_language_iff _).mp y).2⟩

theorem different (l : canonical z) (t : trigger z) :
    Overall.Cap.packaged z true ∧ page (size z)∈Q ∧ (∃ s, shell (size z) s) ∧
    (fit (size z) (candidate (unsealed z)) ∧ ¬honest (size z) (candidate (unsealed z)) ∧
      fit (size z) (candidate (cap z)) ∧ ¬honest (size z) (candidate (cap z))) ∧
    ∀ s, shell (size z) s →
      critical z s (candidate (unsealed z)) ∧
      ¬ContractibleSpace (Times (size z) s (candidate (unsealed z))) ∧
      ContractibleSpace (Times (size z) s (candidate (cap z))) ∧
      ∀ q∈Overall.Cap.box z, ContractibleSpace ↥(tests z s (candidate (cap z)) q) :=
  ⟨Overall.Cap.paired_data true z,admits _,frames _,both_bad l,fun _ e =>
    ⟨(position l e).mpr t,(unbroken l e).1.mpr t,(unbroken l e).2,collapse e⟩⟩

def marked : Language := {z | canonical z ∧
  ∀ s, shell (size z) s → critical z s (candidate (unsealed z))}
theorem hard : marked = Overall.Cap.hardFiber ∧ NPComplete marked := by
  have f : marked = Overall.Cap.hardFiber := by
    ext z
    rw [Overall.Cap.label]
    refine and_congr_right fun l => ⟨fun q => ?_,fun t _ e => (position l e).mpr t⟩
    obtain ⟨s,e⟩ := frames (size z)
    exact (position l e).mp (q s e)
  exact ⟨f,f.symm ▸ Overall.Cap.complete.1⟩

end
end KnotRoundTrip.Next.Shore.Pick
