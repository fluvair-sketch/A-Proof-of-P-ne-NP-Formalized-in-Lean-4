import FWShoreTable

/-! Each observation is a Boolean formula on the original input.
    One copy of every formula is charged for every listed label,
    together with a possible negation and a conjunction.  This is
    an explicit construction, with no sharing discount assumed. -/
namespace FinalWeave.ShoreFeature
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits)
open CoastlineQ.Quant
open scoped Classical
noncomputable section

variable {n : ℕ}

def label (e : List BoolFormula) (x : Bits) : Bits :=
  e.map fun F => F.eval (Table.atBit x)

@[simp] theorem label_length (e : List BoolFormula) (x : Bits) :
    (label e x).length=e.length := by simp [label]

def weight (e : List BoolFormula) := (e.map BoolFormula.size).sum + 2*e.length
def gates (e : List BoolFormula) (k : ℕ) := 2+(weight e+2)*k

theorem weight_cons (F : BoolFormula) (e : List BoolFormula) :
    weight (F::e)=weight e+F.size+2 := by
  simp only [weight,List.map_cons,List.sum_cons,List.length_cons]
  omega

theorem pattern (e : List BoolFormula) (legal : ∀ F∈e, Groups.legal n F) (y : Bits) :
    ∃ G : BoolFormula, Groups.legal n G ∧ G.size≤1+weight e ∧
      ∀ x : Bits, G.eval (Table.atBit x)=true ↔ label e x=y := by
  induction e generalizing y with
  | nil =>
    cases y with
    | nil =>
      exact ⟨.tru,by simp [Groups.legal,BoolFormula.vars],
        by simp [BoolFormula.size],by simp [label,BoolFormula.eval]⟩
    | cons =>
      exact ⟨.fls,by simp [Groups.legal,BoolFormula.vars],
        by simp [BoolFormula.size],by simp [label,BoolFormula.eval]⟩
  | cons H e ih =>
    cases y with
    | nil =>
      exact ⟨.fls,by simp [Groups.legal,BoolFormula.vars],
        by simp [BoolFormula.size],by simp [label,BoolFormula.eval]⟩
    | cons a y =>
      obtain ⟨G,safe,cost,yes⟩ := ih (fun F h => legal F (List.mem_cons_of_mem _ h)) y
      let lit : BoolFormula := if a then H else .neg H
      have test (x : Bits) :
          lit.eval (Table.atBit x)=true ↔ H.eval (Table.atBit x)=a := by
        cases a <;> simp [lit,BoolFormula.eval]
      have ok : Groups.legal n lit := by
        cases a <;> exact legal H (List.mem_cons_self ..)
      have bound : lit.size ≤ H.size+1 := by cases a <;> simp [lit,BoolFormula.size]
      refine ⟨.conj lit G,?_,?_,fun x => ?_⟩
      · intro i h
        exact (Finset.mem_union.mp h).elim (ok i) (safe i)
      · rw [BoolFormula.size,weight_cons];omega
      rw [BoolFormula.eval,Bool.and_eq_true,test,yes]
      simp [label]

theorem table (e : List BoolFormula) (legal : ∀ F∈e, Groups.legal n F) (T : Finset Bits) :
    ∃ G : BoolFormula, Groups.legal n G ∧ G.size≤1+(weight e+2)*T.card ∧
      ∀ x : Bits, G.eval (Table.atBit x)=true ↔ label e x∈T := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨.fls,by simp [Groups.legal,BoolFormula.vars],by simp [BoolFormula.size],
      by simp [BoolFormula.eval]⟩
  | @insert y T fresh ih =>
    obtain ⟨F,safe,cost,yes⟩ := ih
    obtain ⟨G,valid,fee,hit⟩ := pattern e legal y
    refine ⟨.disj G F,?_,?_,fun x => ?_⟩
    · intro i mem
      exact (Finset.mem_union.mp mem).elim (valid i) (safe i)
    · rw [BoolFormula.size,Finset.card_insert_of_notMem fresh,Nat.mul_succ];omega
    rw [BoolFormula.eval,Bool.or_eq_true,hit,yes,Finset.mem_insert]

theorem compile (pos : 0<n) (e : List BoolFormula) (legal : ∀ F∈e, Groups.legal n F)
    (U : Set Bits) (T : Finset Bits) (neg : Bool)
    (law : ∀ x : Bits, x.length=n → (x∈U ↔ if neg then label e x ∉ T else label e x ∈ T)) :
    ∃ C : RawCircuit, C.WellFormed n ∧ C.length≤gates e T.card ∧
      C.encode.length≤Table.price n (gates e T.card) ∧
      ∀ x : Bits, x.length=n → (Binary.observe C x=true ↔ x∈U) := by
  obtain ⟨F,valid,cost,yes⟩ := table e legal T
  let G : BoolFormula := if neg then .neg F else F
  have safe : Groups.legal n G := by cases neg <;> exact valid
  have small : G.size≤gates e T.card := by
    unfold gates
    cases neg <;> simp only [G,Bool.false_eq_true,ite_false,ite_true,BoolFormula.size] <;> omega
  obtain ⟨wf,len,read⟩ := Raw.render n G pos safe
  have cheap := len.le.trans small
  refine ⟨_,wf,cheap,?_,fun x hx => ?_⟩
  · exact (RawCircuit.encode_length_le _ _ _ rfl wf.2).trans (Table.mono cheap)
  rw [read x hx,law x hx]
  cases neg
  · exact yes x
  change (!(F.eval (Table.atBit x)))=true ↔ label e x ∉ T
  rw [Bool.not_eq_true',← Bool.not_eq_true,yes]

def wires (S : List (Fin n)) := S.map fun j => BoolFormula.var j.val

theorem wires_exact (S : List (Fin n)) (x : Bits) (k : ℕ) :
    label (wires S) x=ShoreTable.label S x ∧
    gates (wires S) k=ShoreTable.gates S.length k ∧
    ∀ F∈wires S, Groups.legal n F := by
  have charge : weight (wires S)=3*S.length := by
    induction S with
    | nil => simp [weight,wires]
    | cons j S ih =>
      change weight ((BoolFormula.var j.val)::wires S)=_
      rw [weight_cons,ih,List.length_cons,BoolFormula.size];omega
  refine ⟨?_,by rw [gates,charge,ShoreTable.gates],?_⟩
  · simp [label,ShoreTable.label,wires,Function.comp_def,BoolFormula.eval]
  intro F h i p
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact (Finset.mem_singleton.mp p).symm ▸ j.isLt

end
end FinalWeave.ShoreFeature

#print axioms FinalWeave.ShoreFeature.pattern
#print axioms FinalWeave.ShoreFeature.table
#print axioms FinalWeave.ShoreFeature.compile
#print axioms FinalWeave.ShoreFeature.wires_exact
