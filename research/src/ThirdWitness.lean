import ThirdSquare
import ThirdAnswer
import Complexitylib.Classes.P.NormalForm

/-! A legal, same-history control. There are no work tapes. The
finite control keeps the original observation from its first use
through the read that resolves the second input. -/
namespace Elevator.Third
open Complexity
noncomputable section

def scanner := Reader.machine 633 953
def control := Reader.task 633 953

theorem tag (b : Bool) : Reader.digit (Γ.ofBool b)=b := by cases b <;> rfl

theorem first_bit (b s : Bool) : Reader.data (Y b s) 633=b := by
  rw [Reader.data,Y,bit633,tag]

theorem context_bit (b s : Bool) : Reader.data (Y b s) 953=s := by
  rw [Reader.data,bit953,tag]

theorem right (b s : Bool) : Reader.answer (Y b s) 633 953=truth b s := by
  rw [Reader.answer,first_bit,context_bit];rfl

theorem certified : CorrectOnFour scanner := by
  intro b s
  rw [←right]
  exact Reader.agrees _ (by decide : 633<953)

theorem timing : scanner.DecidesInTime control (fun _ => 954) :=
  Reader.actual_time (by decide : 633<953)

theorem inP : control∈P := by
  apply mem_P_iff_decidesInTime_polynomial.mpr
  refine ⟨0,scanner,Polynomial.C 954,?_⟩
  simp only [Polynomial.eval_C]
  exact timing

theorem truth_table (b s : Bool) : Y b s∈control ↔ Y b s∈Circuit.closed := by
  change Reader.answer (Y b s) 633 953=true ↔ _
  rw [right,(legal b s).1]

theorem along (x : Bits) (t : ℕ) (le : t≤953) :
    pos scanner x t=t ∧ read scanner x t=tape x t ∧ ¬scanner.halted (run scanner x t) :=
  Reader.physical x 633 le

theorem on_all (b s : Bool) :
    arrival scanner (Y b s) 633 633 ∧ arrival scanner (Y b s) 953 953 ∧
    read scanner (Y b s) 633=Γ.ofBool b ∧ read scanner (Y b s) 953=Γ.ofBool s ∧
    (∀ i : ℕ, 633 < i → ∀ l : i≤953, (run scanner (Y b s) i).state=
      (some (⟨i,Nat.lt_succ_of_le l⟩,b) : Reader.Q 953)) ∧
    exactly scanner (Y b s) (truth b s) 954 := by
  have a (t : ℕ) (le : t≤953) : arrival scanner (Y b s) t t :=
    ⟨(along _ _ le).1,fun j lt => ((along _ _ (lt.le.trans le)).1).trans_lt lt⟩
  refine ⟨a _ (by decide),a _ le_rfl,?_,?_,?_,?_⟩
  · exact (along _ _ (by decide : 633≤953)).2.1.trans (bit633 _ _)
  · exact (along _ _ le_rfl).2.1.trans (bit953 _ _)
  · intro i p l
    have e := Reader.memory (Y b s) p l
    rw [first_bit] at e
    exact e
  · obtain ⟨h,endAt,u⟩ := Reader.finish (Y b s) (by decide : 633<953)
    have q : run scanner (Y b s) 954=Reader.endCfg 633 953 (Y b s) := sim scanner h
    rw [exactly,q,←right]
    exact ⟨endAt,u⟩

theorem attained :
    CorrectOnFour scanner ∧ (∀ t, defended scanner t ↔ t<953) ∧
    (∀ t, scanner.halted (run scanner anchor t) → 954≤t) ∧
    exactly scanner anchor false 954 := by
  have r := on_all true true
  exact ⟨certified,holds_until r.2.1,fun _ => delay certified r.2.1,r.2.2.2.2.2⟩

end
end Elevator.Third
#print axioms Elevator.Third.inP
#print axioms Elevator.Third.on_all
#print axioms Elevator.Third.attained
