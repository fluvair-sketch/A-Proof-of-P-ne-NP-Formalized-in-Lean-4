import ThirdNet
import ThirdWords

/-! Same anchor, same machine, two actual transitions in one run.
At the first transition an opposite-answer rival is separated and
another survives. At the second, each individual constraint still
has an opposing rival, but the intersection does not on this family. -/
namespace Elevator.Third
open Complexity
open scoped Classical
noncomputable section

def anchor := Y true true
def side := Y false true
def later := Y true false
def family (x : Bits) := ∃ b s, x=Y b s
def rival (x : Bits) := family x ∧ x.length=anchor.length ∧ x∈Circuit.closed

theorem three :
    anchor∉Circuit.closed ∧ rival side ∧ rival later := by
  refine ⟨fun h => Bool.false_ne_true ((legal true true).1.mp h),?_,?_⟩
  · exact ⟨⟨false,true,rfl⟩,(length false true).trans (length true true).symm,
      (legal false true).1.mpr rfl⟩
  · exact ⟨⟨true,false,rfl⟩,(length true false).trans (length true true).symm,
      (legal true false).1.mpr rfl⟩

variable {n j k : ℕ} {M : TM n}
def CorrectOnFour (M : TM n) := ∀ b s, Verdict M (Y b s) (truth b s)
def defended (M : TM n) (t : ℕ) := ∃ y, rival y ∧ joint M anchor y t

theorem first_closure (h : arrival M anchor 633 j) (b s : Bool) :
    samePast M anchor (Y b s) j ∧
    (joint M anchor (Y b s) j ↔ b=true) := by
  have p : agrees anchor (Y b s) 633 := pre633 _ _ _ _
  refine ⟨(same_arrival h p).1,?_⟩
  rw [safe_cross _ _ _ h p]
  change tape (Screen.board true (sample true)) _=tape (Screen.board b (sample s)) _ ↔ _
  rw [bit633,bit633]
  cases b <;> decide

theorem last_closure (h : arrival M anchor 953 k) (b s : Bool) :
    (samePast M anchor (Y b s) k ↔ b=true) ∧
    (current M anchor (Y b s) k ↔ s=true) ∧
    (joint M anchor (Y b s) k ↔ b=true ∧ s=true) := by
  have prior : samePast M anchor (Y b s) k ↔ b=true := by
    rw [spatial,(old_cross M anchor h).1]
    constructor
    · intro g
      have at633 := g 633 (by decide)
      change tape (Screen.board true (sample true)) _=tape (Screen.board b (sample s)) _ at at633
      rw [bit633,bit633] at at633
      cases b <;> first | rfl | contradiction
    · rintro rfl;exact pre953 true true s
  have now : current M anchor (Y b s) k ↔ s=true := by
    rw [current,h.1,anchor,bit953,bit953]
    cases s <;> decide
  exact ⟨prior,now,and_congr prior now⟩

theorem eliminated (h : arrival M anchor 953 k) : ¬defended M k := by
  rintro ⟨x,⟨⟨b,s,rfl⟩,_,yes⟩,e⟩
  obtain ⟨rfl,rfl⟩ := (last_closure h b s).2.2.mp e
  exact three.1 yes

theorem holds_until (h : arrival M anchor 953 k) (t : ℕ) : defended M t ↔ t<k := by
  constructor
  · rintro ⟨y,r,p⟩
    by_contra! ge
    exact eliminated h ⟨y,r,move M _ _ ge p⟩
  · intro l
    exact ⟨later,three.2.2,(intersection M _ _ _).mpr
      (before M ((last_closure h true false).1.mpr rfl) l)⟩

theorem forced_events (ok : CorrectOnFour M) :
    ∃ j k : ℕ, arrival M anchor 633 j ∧ arrival M anchor 953 k ∧
      633≤j ∧ j+320≤k := by
  have a : Verdict M anchor false := ok true true
  have b : Verdict M side true := ok false true
  have z : Verdict M later true := ok true false
  have u : agrees anchor side 633 := pre633 true false (sample true) (sample true)
  have v : agrees anchor later 953 := pre953 true true false
  obtain ⟨j,h,_⟩ := forced (by decide : 0<633) u a b (by decide)
  obtain ⟨k,g,_⟩ := forced (by decide : 0<953) v a z (by decide)
  have cost := time_gap h g (by decide : 633<953)
  rw [show 953-633=320 by decide] at cost
  exact ⟨j,k,h,g,h.1.symm.trans_le (speed M anchor j),cost⟩

theorem last_real (ok : CorrectOnFour M) (g : arrival M anchor 953 k) :
    ¬M.halted (run M anchor k) := by
  exact needs_more ((last_closure g true false).1.mpr rfl)
    (show Verdict M anchor false from ok true true) (ok true false) (by decide)

theorem delay (ok : CorrectOnFour M) (g : arrival M anchor 953 k) {t : ℕ}
    (stop : M.halted (run M anchor t)) : k<t :=
  lt_of_not_ge fun le => last_real ok g (by rw [after M anchor le stop];exact stop)

theorem third (ok : CorrectOnFour M) :
    ∃ j k : ℕ, arrival M anchor 633 j ∧ arrival M anchor 953 k ∧ j+320≤k ∧
      (∀ t, defended M t ↔ t<k) ∧
      (∀ t, M.halted (run M anchor t) → k<t) ∧
      (samePast M anchor side j ∧ ¬joint M anchor side j ∧ joint M anchor later j) ∧
      (current M anchor side k ∧ samePast M anchor later k ∧ ¬defended M k) ∧
      (M.step (run M anchor j)=some (run M anchor (j+1))) ∧
      (M.step (run M anchor k)=some (run M anchor (k+1))) := by
  obtain ⟨j,k,h,g,_,le⟩ := forced_events ok
  have early := first_closure h false true
  have a := last_closure g false true
  have b := last_closure g true false
  have mid := (first_closure h true false).2.mpr rfl
  have go : ¬M.halted (run M anchor j) := fun s => (show ¬ k<j by omega) (delay ok g s)
  exact ⟨j,k,h,g,le,holds_until g,fun _ => delay ok g,
    ⟨early.1,fun e => Bool.false_ne_true (early.2.mp e),mid⟩,
    ⟨a.2.1.mpr rfl,b.1.mpr rfl,eliminated g⟩,
    (on_time M anchor j go).2.1,(on_time M anchor k (last_real ok g)).2.1⟩

end
end Elevator.Third
#print axioms Elevator.Third.first_closure
#print axioms Elevator.Third.last_closure
#print axioms Elevator.Third.third
