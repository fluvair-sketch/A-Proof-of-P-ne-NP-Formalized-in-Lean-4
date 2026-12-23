import BatteryAnchor
import ThirdNet

/-! Joint compatibility at an action, with distinct old and new
questions. The classification is about semantic information, not
about the efficiency of decoding it. -/
namespace Elevator.Third.Dynamic
open scoped Classical
noncomputable section
variable {X A B : Type} (H : X → A) (R : X → B)
def together (x y : X) := H x=H y ∧ R x=R y
def mixed (Q : X → Prop) (x : X) :=
  ∃ y, together H R x y ∧ ¬(Q x ↔ Q y)
def change (Q T : X → Prop) (x : X) := ¬(Q x ↔ T x)

theorem intersection (Q : X → Prop) (x : X) :
    mixed H R Q x ↔ ∃ y, H x=H y ∧ R x=R y ∧ ¬(Q x ↔ Q y) := by
  simp only [mixed,together,and_assoc]

/-- For all active inputs at a given history the shield remains
precisely when the two truth classes realize the very same readings. -/
theorem coverage (Q : X → Prop) (p : A) :
    (∀ x, H x=p → mixed H R Q x) ↔ ∀ b : B,
      (∃ x, H x=p ∧ R x=b ∧ Q x) ↔ ∃ y, H y=p ∧ R y=b ∧ ¬Q y := by
  constructor
  · intro intact b
    constructor
    · rintro ⟨x,h,r,q⟩
      obtain ⟨y,⟨a,c⟩,d⟩ := intact x h
      exact ⟨y,a.symm.trans h,c.symm.trans r,fun v => d (iff_of_true q v)⟩
    · rintro ⟨x,h,r,q⟩
      obtain ⟨y,⟨a,c⟩,d⟩ := intact x h
      exact ⟨y,a.symm.trans h,c.symm.trans r,
        Classical.byContradiction fun v => d (iff_of_false q v)⟩
  · intro e x h
    by_cases pos : Q x
    · obtain ⟨y,a,b,no⟩ := (e (R x)).mp ⟨x,h,rfl,pos⟩
      exact ⟨y,⟨h.trans a.symm,b.symm⟩,fun v => no (v.mp pos)⟩
    · obtain ⟨y,a,b,yes⟩ := (e (R x)).mpr ⟨x,h,rfl,pos⟩
      exact ⟨y,⟨h.trans a.symm,b.symm⟩,fun v => pos (v.mpr yes)⟩

theorem drift (Q T : X → Prop) (x : X) (old : ¬mixed H R Q x) :
    mixed H R T x ↔ mixed H R (change Q T) x := by
  have eq (y : X) (e : together H R x y) : Q x ↔ Q y :=
    Classical.byContradiction fun h => old ⟨y,e,h⟩
  apply exists_congr
  intro y
  apply and_congr_right
  intro e
  have v := eq y e
  unfold change
  tauto

theorem fixed (Q : X → Prop) (x : X)
    (known : ∀ y, H x=H y → (Q x ↔ Q y)) : ¬mixed H R Q x := by
  rintro ⟨y,h,d⟩
  exact d (known y h.1)

/-- A yes/no output at this instant is possible on the full class
iff the combined observation has a single truth value there. -/
theorem last (Q : X → Prop) (x : X) :
    mixed H R Q x ↔ ∀ b : Bool, ∃ y, together H R x y ∧ ¬(b=true ↔ Q y) := by
  constructor
  · rintro ⟨y,h,d⟩ b
    by_cases p : b=true ↔ Q x
    · exact ⟨y,h,fun e => d (p.symm.trans e)⟩
    · exact ⟨x,⟨rfl,rfl⟩,p⟩
  · intro defeat
    obtain ⟨y,h,e⟩ := defeat (decide (Q x))
    exact ⟨y,h,fun p => e (decide_eq_true_iff.trans p)⟩

open Battery
def sensor (t : ℕ) (a : Seed) := level a t
def historyAt (t : ℕ) (a : Seed) := log a t
def questionAt (t : ℕ) (a : Seed) := live a t

theorem calibration (t : ℕ) :
    (∀ b c, together (historyAt t) (sensor t) b c ↔ log b (t+1)=log c (t+1)) ∧
    ¬mixed (historyAt t) (sensor t) (questionAt t) none ∧
    mixed (historyAt t) (sensor t) (questionAt (t+1)) none ∧
    mixed (historyAt t) (sensor t) (change (questionAt t) (questionAt (t+1))) none := by
  have mem (b c : Seed) : together (historyAt t) (sensor t) b c ↔
      log b (t+1)=log c (t+1) := by
    constructor
    · rintro ⟨past,now⟩
      funext j
      rcases Nat.lt_succ_iff_lt_or_eq.mp j.isLt with lt|eq
      · exact congrFun past ⟨_,lt⟩
      · change level b j.val=level c j.val
        rw [eq];exact now
    · intro e
      exact ⟨remembers (Nat.le_succ _) e,congrFun e (Fin.last t)⟩
  have old : ¬mixed (historyAt t) (sensor t) (questionAt t) none := by
    rintro ⟨b,h,ne⟩
    have e : level none t=level b t := h.2
    exact ne (by unfold questionAt live;rw [e])
  have new : mixed (historyAt t) (sensor t) (questionAt (t+1)) none :=
    ⟨some (t+1),(mem _ _).mpr (first_appearance _).1,
      fun e => (opposite _).2 (e.mp (opposite _).1)⟩
  exact ⟨mem,old,new,(drift _ _ _ _ _ old).mp new⟩

end
end Elevator.Third.Dynamic
#print axioms Elevator.Third.Dynamic.coverage
#print axioms Elevator.Third.Dynamic.drift
#print axioms Elevator.Third.Dynamic.calibration
