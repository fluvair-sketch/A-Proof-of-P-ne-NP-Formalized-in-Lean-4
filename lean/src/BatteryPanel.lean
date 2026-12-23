import BatteryAnchor
import WitnessScreenResult

/-!
Reuse the actual equal-length Screen boards. The rule may read every
previous capacity and every previous moving board in full. It also
receives the current observations of the moving and fixed questions.
A general observation map R can even be the identity.
-/
namespace Elevator.Battery.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

variable {Z : Type} (φ : CNF) (R : Screen.Bits → Z)
def current (a : Seed) (t : ℕ) := Screen.board (fired a t) φ
def initial (a : Seed) := Screen.board a.isSome φ
def now (a : Seed) (t : ℕ) := current φ a t ∈ Circuit.closed
def original (a : Seed) (_ : ℕ) := initial φ a ∈ Circuit.closed

abbrev View (Z : Type) (t : ℕ) := Log t × (Fin t → Screen.Bits) × Z × Z
def observe (a : Seed) (t : ℕ) : View Z t :=
  (log a t, fun i => current φ a i.val, R (current φ a t), R (initial φ a))

theorem meaning (a : Seed) (t : ℕ) :
    (now φ a t ↔ ¬φ.Satisfiable ∨ live a t) ∧
    (original φ a t ↔ ¬φ.Satisfiable ∨ forever a t) := by
  simp only [now,current,original,initial,Screen.language,alive,forever]
  cases a with
  | none => simp [fired]
  | some m =>
    cases b : fired (some m) t <;> simp

theorem recall_view : Decision.Recall (observe φ R) := by
  intro a b t s le h
  rcases le.eq_or_lt with rfl|lt
  · exact h
  · simp only [observe,Prod.mk.injEq] at h ⊢
    exact ⟨remembers lt.le h.1,funext fun j => congrFun h.2.1 ⟨j.val,j.isLt.trans lt⟩,
      congrArg R (congrFun h.2.1 ⟨s,lt⟩),h.2.2.2⟩

def blind := R (Screen.board false φ)=R (Screen.board true φ)

theorem twins (e : blind φ R) (t : ℕ) :
    observe φ R none t = observe φ R (some t) t := by
  simp only [observe,Prod.mk.injEq]
  refine ⟨(first_appearance t).1,?_,?_,e⟩
  · funext i
    simp only [current,fired,decide_eq_false (Nat.not_le.mpr i.isLt)]
  · simp only [current,fired,le_refl,decide_true]
    exact e

theorem distinguishes (e : ¬blind φ R) {u v : Bool}
    (eq : R (Screen.board u φ)=R (Screen.board v φ)) : u=v := by
  cases u <;> cases v
  · rfl
  · exact (e eq).elim
  · exact (e eq.symm).elim
  · rfl

theorem cost (q : Question)
    (law : ¬φ.Satisfiable → ∀ a t, q a t)
    (fixedLaw : ∀ t, q none t)
    (fail : φ.Satisfiable → ∀ t, ¬q (some t) t)
    (visible : ¬blind φ R → ∀ a b, observe φ R a 0 = observe φ R b 0 → (q a 0 ↔ q b 0)) :
    ¬Decision.solved (observe φ R) q ↔ φ.Satisfiable ∧ blind φ R := by
  rw [Decision.diagonal (observe φ R) q (recall_view φ R)]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,p,bad⟩ := h 0
    constructor
    · exact Classical.byContradiction fun no => bad (iff_of_true (law no a 0) (law no b 0))
    · exact Classical.byContradiction fun e => bad (visible e a b p)
  · rintro ⟨sat,mask⟩
    exact ⟨none,fun t => ⟨some t,twins φ R mask t,fun g => fail sat t (g.mp (fixedLaw t))⟩⟩

theorem now_iff :
    ¬Decision.solved (observe φ R) (now φ) ↔ φ.Satisfiable ∧ blind φ R := by
  refine cost φ R (now φ) (fun no a t => (meaning φ a t).1.mpr (.inl no))
    (fun t => (meaning φ _ _).1.mpr (.inr (opposite t).1)) ?_ ?_
  · intro sat t p
    exact ((meaning φ _ _).1.mp p).elim (fun h => h sat) (opposite t).2
  · intro e a b eq
    have same := congrArg (fun z : View Z 0 => z.2.2.1) eq
    have x := distinguishes φ R e (u:=fired a 0) (v:=fired b 0) same
    rw [now,now,current,current,x]

theorem original_iff :
    ¬Decision.solved (observe φ R) (original φ) ↔ φ.Satisfiable ∧ blind φ R := by
  refine cost φ R (original φ) (fun no a t => (meaning φ a t).2.mpr (.inl no))
    (fun t => (meaning φ none t).2.mpr (.inr rfl)) ?_ ?_
  · intro sat t
    simp [original,initial,Screen.language,sat]
  · intro see a b p
    have same := congrArg (fun z : View Z 0 => z.2.2.2) p
    have x := distinguishes φ R see (u:=a.isSome) (v:=b.isSome) same
    rw [original,original,initial,initial,x]

end
end Elevator.Battery.Panel
#print axioms Elevator.Battery.Panel.now_iff
#print axioms Elevator.Battery.Panel.original_iff
