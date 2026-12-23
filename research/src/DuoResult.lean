import DuoLoop
import DuoFilling
import DuoCost

/-! The small control is part of two total FP right inverses of
the same complete support compression. These programs cannot
consult the source, and the Q frame is fixed independently. -/
namespace KnotRoundTrip.Next.Shore.Duo
open Complexity Complexity.SAT BarrierRoundTrip
open Chambers.Geo (Space cube unit corner line along)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {d e : Bool} {a : TotalAssignment} {s z : Bits} {p q : Space}

open Overall (compress fixed)
def expand (d : Bool) (z : Bits) :=
  if z=fixed [] then word d else Overall.Expand.emit true z
theorem fast (d : Bool) : expand d∈FP :=
  (Board.eq_fp id_mem_FP (constFn_mem_FP (fixed []))).ite_mem_FP
    (constFn_mem_FP (word d)) (Overall.Expand.fast true)
theorem preserves (d : Bool) (z : Bits) :
    compress (expand d (compress z))=compress z ∧
    (expand d (compress z)∈ThreeSAT.language ↔ z∈ThreeSAT.language) := by
  have e : compress (expand d (compress z))=compress z := by
    unfold expand;split
    · next k => exact (empty _).trans k.symm
    exact Overall.Expand.fixed_point _ _
  exact ⟨e,by rw [←Overall.verdict,←Overall.verdict z,e]⟩
theorem identity (d : Bool) : expand d (fixed [])=word d := ite_eq_left rfl
def L := (word true).length
theorem period (d : Bool) : (word d).length=L := (length d).trans (length true).symm
theorem different (h : Pick.shell L s) :
    ¬ContractibleSpace (Pick.Times L s (Pick.candidate (word true))) ∧
    ContractibleSpace (Pick.Times L s (Pick.candidate (word false))) := by
  refine ⟨mt (Pick.geometry h (three true)).contractibleSpace_iff.mp essential,?_⟩
  rw [←period false] at h ⊢
  exact (Pick.geometry h (three false)).contractibleSpace_iff.mpr contracts
theorem bad (d : Bool) :
    Pick.fit L (Pick.candidate (word d)) ∧ ¬Pick.honest L (Pick.candidate (word d)) := by
  have s := (ThreeSAT.encode_mem_language_iff (form d)).mp (yes d)
  have r := Pick.handles (three d)
  rw [←period d];exact ⟨r.1,fun h => r.2.1.mp h s.2⟩
theorem example_pair :
    (∀ d, expand d∈FP ∧ ∀ x, compress (expand d (compress x))=compress x ∧
      (expand d (compress x)∈ThreeSAT.language ↔ x∈ThreeSAT.language)) ∧
    (∀ d, (form d).Is3CNF ∧ (word d).length=40 ∧ compress (word d)=fixed [] ∧
      expand d (fixed [])=word d ∧ Thread.best (word d) top ∧
      Pick.fit L (Pick.candidate (word d)) ∧ ¬Pick.honest L (Pick.candidate (word d))) ∧
    (Pick.candidate (word true)).length=(Pick.candidate (word false)).length ∧
    Pick.page L∈Q ∧ (∃ s, Pick.shell L s) ∧
    ¬ContractibleSpace ↥(cube (form true)) ∧ ContractibleSpace ↥(cube (form false)) ∧
    ∀ s, Pick.shell L s →
      ¬ContractibleSpace (Pick.Times L s (Pick.candidate (word true))) ∧
      ContractibleSpace (Pick.Times L s (Pick.candidate (word false))) :=
  ⟨fun d => ⟨fast d,preserves d⟩,fun d => ⟨three d,length d,empty d,identity d,peak d,bad d⟩,
    same_bill,Pick.admits _,Pick.frames _,essential,contracts,fun _ h => different h⟩

end
end KnotRoundTrip.Next.Shore.Duo
