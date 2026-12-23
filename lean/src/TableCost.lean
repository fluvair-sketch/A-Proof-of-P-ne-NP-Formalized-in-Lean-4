import ClauseCount
import ParitySmall
import SlotProgram

/-!
Universal length-L promise: all exact 3SAT witness tables of inputs
of bit length at most L, extended by zero outside their legal range.
Nonuniform masks may be dense, and the circuit receives the full table.
-/
namespace VerifierLift.Tables
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open VerifierLift.Count Parity
open Source (Word)

abbrev Index (L : ℕ) := ↥(keySet (L+1) fun _ => True)
abbrev Table (L : ℕ) := Index L → Parity.F
def tab (L : ℕ) (x : Word) : Table L := fun w =>
  if ThreeSAT.Witness x w.val then 1 else 0
def promise (L : ℕ) : Set (Table L) := {v | ∃ x : Word, x.length ≤ L ∧ v = tab L x}

variable {L m : ℕ}

/-- A single table is all the nonconstant entries of the 19-by-19
slices. Forgetting redundant data loses no information. -/
theorem decode_cost {x : Word} (len : x.length ≤ L) {q : ℕ} (hq : 15 ≤ q) :
    tab L x ≠ 0 ↔ x ∈ Source.expensive q := by
  rw [Source.threshold hq,ThreeSAT.mem_language_iff_witness]
  constructor
  · intro ne
    by_contra! no
    exact ne (funext fun w => by simp [tab,no w.val])
  · rintro ⟨w,h⟩ eq
    let i : Index L := ⟨w,mem_keySet.mpr ⟨(ThreeSAT.witness_length_le _ _ h).trans
      (Nat.succ_le_succ len),trivial⟩⟩
    have bad := congrFun eq i
    simp [tab,i,h] at bad

abbrev Description (L : ℕ) := Fin (L+1) × ↥(allowed L)

def meaning (z : Description L) : Table L := fun w =>
  if w.val.length ≤ z.1.val+1 ∧ ∀ c ∈ z.2.val, Clause.eval w.val c = true then 1 else 0

theorem represents {x : Word} (len : x.length ≤ L) (nz : tab L x ≠ 0) :
    ∃ z : Description L, meaning z = tab L x := by
  have hit := (decode_cost len (q:=15) le_rfl).mp nz
  rw [Source.threshold (by decide : 15 ≤ 15),ThreeSAT.mem_language_iff_witness] at hit
  obtain ⟨w,⟨φ,rfl,_,_⟩,ok⟩ := hit
  let z : Description L := ⟨⟨φ.encode.length,Nat.lt_succ_of_le len⟩,
    ⟨φ.toFinset,eligible ((ThreeSAT.Syntax.encode_mem_language_iff _).mp ok) len⟩⟩
  refine ⟨z,?_⟩
  funext a
  have test : ThreeSAT.Witness φ.encode a.val ↔ a.val.length ≤ φ.encode.length+1 ∧
      ∀ c ∈ φ.toFinset, Clause.eval a.val c = true := by
    simp only [List.mem_toFinset]
    constructor
    · rintro ⟨⟨ψ,e,h,sat⟩,_⟩
      have e' := CNF.encode_injective e
      subst ψ
      exact ⟨h,List.all_eq_true.mp sat⟩
    · rintro ⟨h,sat⟩
      exact ⟨⟨φ,rfl,h,List.all_eq_true.mpr sat⟩,ok⟩
  by_cases hw : ThreeSAT.Witness φ.encode a.val
  · have good := test.mp hw
    simp only [meaning,z,tab,ite_eq_left hw,ite_eq_left good]
  · have bad := mt test.mpr hw
    simp only [meaning,z,tab,ite_eq_right hw,ite_eq_right bad]

theorem description_bound (hm : 0 < m) (budget : L ≤ m^4) :
    Fintype.card (Description L) ≤ 2^(8*m^3) := by
  have h : L+1 ≤ 2^(4*m^3) := by
    have h1 : m ≤ m^3 := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ 3 by decide)
    have h2 : m^4 < (2^m)^4 := Nat.pow_lt_pow_left m.lt_two_pow_self (by decide)
    rw [← pow_mul] at h2
    exact (Nat.succ_le_of_lt (budget.trans_lt h2)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  unfold Description
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  have b := Nat.mul_le_mul h (constraints hm budget)
  rw [← pow_add,show 4*m^3 + 4*m^3 = 8*m^3 by omega] at b
  exact b

/-- At most 8m^3 products when L ≤ m^4. There is no oracle cost
claim for obtaining the exponentially many candidate bits. -/
theorem upper (hm : 0 < m) (budget : L ≤ m^4) :
    Parity.Solves (promise L) (8*m^3) := by
  obtain ⟨f,hf,z,ok⟩ := Parity.short_description meaning (description_bound hm budget)
  refine ⟨f,hf,z,?_⟩
  rintro _ ⟨x,len,rfl⟩
  by_cases e : tab L x = 0
  · simp [e,z]
  · exact ok _ (represents len e)

theorem readout (hm : 0 < m) (budget : L ≤ m^4) :
    ∃ f : Wire (Table L), Parity.Computes (8*m^3) f ∧
      ∀ x : Word, x.length ≤ L → ∀ q ≥ 15,
        (f (tab L x) ≠ 0 ↔ x ∈ Source.expensive q) := by
  obtain ⟨f,hf,_,ok⟩ := upper hm budget
  exact ⟨f,hf,fun x len _ hq => (not_congr (ok _ ⟨x,len,rfl⟩)).trans (decode_cost len hq)⟩

end
end VerifierLift.Tables
