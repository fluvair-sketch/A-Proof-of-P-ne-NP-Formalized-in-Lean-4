import QuantRaw

/-! A single circuit for a whole observation partition.  Each row of
    the chosen list is a conjunction on the observed input positions.
    Either the positive list or the exceptional list may be used.
    Charge every literal, connective and repeated address reference. -/
namespace FinalWeave.ShoreTable
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits)
open CoastlineQ.Quant
open scoped Classical
noncomputable section

variable {n : ℕ}

def label (S : List (Fin n)) (x : Bits) : Bits := S.map fun j => Table.atBit x j.val

@[simp] theorem label_length (S : List (Fin n)) (x : Bits) :
    (label S x).length=S.length := by simp [label]

def gates (d k : ℕ) := 2+(3*d+2)*k

theorem pattern (S : List (Fin n)) (y : Bits) :
    ∃ F : BoolFormula, Groups.legal n F ∧ F.size ≤ 1+3*S.length ∧
      ∀ x : Bits, F.eval (Table.atBit x)=true ↔ label S x=y := by
  induction S generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨.tru,by simp [Groups.legal,BoolFormula.vars],by simp [BoolFormula.size],
        by simp [label,BoolFormula.eval]⟩
    | cons => exact ⟨.fls,by simp [Groups.legal,BoolFormula.vars],by simp [BoolFormula.size],
        by simp [label,BoolFormula.eval]⟩
  | cons j S ih =>
    cases y with
    | nil =>
      exact ⟨.fls,by simp [Groups.legal,BoolFormula.vars],
        by simp [BoolFormula.size],by simp [label,BoolFormula.eval]⟩
    | cons a y =>
      obtain ⟨F,legal,cost,yes⟩ := ih y
      let lit : BoolFormula := if a then .var j.val else .neg (.var j.val)
      have ok : Groups.legal n lit := by
        intro i mem
        have e : i=j.val := by cases a <;> simpa [lit,BoolFormula.vars] using mem
        exact e.symm ▸ j.isLt
      have bound : lit.size≤2 := by cases a <;> simp [lit,BoolFormula.size]
      have test (x : Bits) : lit.eval (Table.atBit x)=true ↔ Table.atBit x j.val=a := by
        cases a <;> simp [lit,BoolFormula.eval]
      refine ⟨.conj lit F,?_,?_,fun x => ?_⟩
      · intro i mem
        exact (Finset.mem_union.mp mem).elim (ok i) (legal i)
      · rw [BoolFormula.size,List.length_cons];omega
      rw [BoolFormula.eval,Bool.and_eq_true,test,yes]
      simp [label]

theorem table (S : List (Fin n)) (T : Finset Bits) :
    ∃ F : BoolFormula, Groups.legal n F ∧ F.size ≤ 1+(3*S.length+2)*T.card ∧
      ∀ x : Bits, F.eval (Table.atBit x)=true ↔ label S x∈T := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨.fls,by simp [Groups.legal,BoolFormula.vars],by simp [BoolFormula.size],
      by simp [BoolFormula.eval]⟩
  | @insert y T fresh ih =>
    obtain ⟨F,legal,cost,yes⟩ := ih
    obtain ⟨G,safe,fee,hit⟩ := pattern S y
    refine ⟨.disj G F,?_,?_,fun x => ?_⟩
    · intro i mem
      exact (Finset.mem_union.mp mem).elim (safe i) (legal i)
    · rw [BoolFormula.size,Finset.card_insert_of_notMem fresh,Nat.mul_succ];omega
    rw [BoolFormula.eval,Bool.or_eq_true,hit,yes,Finset.mem_insert]

theorem compile (pos : 0<n) (S : List (Fin n)) (U : Set Bits) (T : Finset Bits)
    (neg : Bool) (law : ∀ x : Bits, x.length=n →
      (x∈U ↔ if neg then label S x ∉ T else label S x ∈ T)) :
    ∃ C : RawCircuit, C.WellFormed n ∧ C.length≤gates S.length T.card ∧
      C.encode.length≤Table.price n (gates S.length T.card) ∧
      ∀ x : Bits, x.length=n → (Binary.observe C x=true ↔ x∈U) := by
  obtain ⟨F,legal,cost,yes⟩ := table S T
  let H : BoolFormula := if neg then .neg F else F
  have valid : Groups.legal n H := by
    cases neg <;> exact legal
  have small : H.size≤gates S.length T.card := by
    unfold gates
    cases neg <;> simp only [H,Bool.false_eq_true,ite_false,ite_true,BoolFormula.size] <;> omega
  obtain ⟨wf,len,read⟩ := Raw.render n H pos valid
  have cheap := len.le.trans small
  refine ⟨_,wf,cheap,?_,fun x hx => ?_⟩
  · exact (RawCircuit.encode_length_le _ _ _ rfl wf.2).trans (Table.mono cheap)
  rw [read x hx,law x hx]
  cases neg
  · exact yes x
  change (!(F.eval (Table.atBit x)))=true ↔ label S x ∉ T
  rw [Bool.not_eq_true',← Bool.not_eq_true,yes]

end
end FinalWeave.ShoreTable

#print axioms FinalWeave.ShoreTable.pattern
#print axioms FinalWeave.ShoreTable.table
#print axioms FinalWeave.ShoreTable.compile
