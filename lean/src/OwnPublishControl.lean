import OwnPace
import Mathlib.Tactic.DeriveFintype

/-! Keep the decision tape private until the transition into halt.
A second work tape shadows its head and carries a permanent mark at
cell one. A control bit stores whether that cell currently holds ONE. -/
namespace CoastlineQ.Own.Publish
open Complexity Complexity.TM
open scoped Classical
noncomputable section

variable {j : ℕ}

def Clean (M : TM j) : Prop :=
  ∀ q i w o, q≠M.qhalt → (M.δ q i w o).2.2.1=Γw.one → (M.δ q i w o).1=M.qhalt

inductive Phase (Q : Type)
  | boot | prepare | run (q : Q) (bit : Bool) | vote (bit : Bool) | halt
  deriving DecidableEq, Fintype

def pack {α : Type} (w : Fin j → α) (o s : α) : Fin (j+2) → α :=
  Fin.snoc (Fin.snoc w o) s

abbrev bank (i : Fin j) : Fin (j+2) := i.castSucc.castSucc
abbrev data (j : ℕ) : Fin (j+2) := (Fin.last j).castSucc
abbrev shadow (j : ℕ) : Fin (j+2) := Fin.last (j+1)

theorem on_bank {α : Type} (w : Fin j → α) (o s : α) (i : Fin j) : pack w o s (bank i)=w i := by
  rw [pack,bank,Fin.snoc_castSucc,Fin.snoc_castSucc]
theorem on_data {α : Type} (w : Fin j → α) (o s : α) : pack w o s (data j) = o := by
  rw [pack,data,Fin.snoc_castSucc,Fin.snoc_last]
theorem on_shadow {α : Type} (w : Fin j → α) (o s : α) : pack w o s (shadow j)=s := by
  rw [pack,shadow,Fin.snoc_last]

theorem lanes {P : Fin (j+2) → Prop}
    (a : ∀ i, P (bank i)) (b : P (data j)) (d : P (shadow j)) : ∀ i, P i := by
  intro i
  refine Fin.lastCases d ?_ i
  intro r
  exact Fin.lastCases b a r

def adjust (s : Γ) (d : Dir3) := if s=Γ.start then Dir3.right else d

def update (s : Γ) (b : Bool) (w : Γw) : Bool :=
  if s=Γ.one then decide (w.toΓ=Γ.one) else b

def machine (A : TM j) : TM (j+2) where
  Q := Phase A.Q
  qstart := .boot
  qhalt := .halt
  δ q i w o := match q with
    | .boot =>
      (.prepare,fun _ => .blank,.blank,.right,fun _ => .right,idleDir o)
    | .prepare =>
      (.run A.qstart false,pack (fun _ => .blank) .blank .one,.blank,
        moveLeftDir i,fun r => moveLeftDir (w r),idleDir o)
    | .run p b =>
      if p=A.qhalt then
        (.vote b,fun _ => .blank,.blank,moveLeftDir i,fun _ => .right,idleDir o)
      else
        let r := A.δ p i (fun a => w (bank a)) (w (data j))
        (.run r.1 (update (w (shadow j)) b r.2.2.1),
          pack r.2.1 r.2.2.1 (readBackWrite (w (shadow j))),.blank,r.2.2.2.1,
          pack r.2.2.2.2.1 r.2.2.2.2.2 (adjust (w (shadow j)) r.2.2.2.2.2),idleDir o)
    | .vote b =>
      if i=Γ.start ∧ o≠Γ.start then (.halt,fun _ => .blank,Γw.ofBool b,.right,fun _ => .right,idleDir o)
      else (.vote b,fun _ => .blank,.blank,moveLeftDir i,fun _ => .right,idleDir o)
    | .halt => (.halt,fun _ => .blank,.blank,.right,fun _ => .right,idleDir o)
  δ_right_of_start := by
    intro q i w o
    cases q with
    | boot | halt => exact ⟨fun _ => rfl,fun _ _ => rfl,idleDir_right_of_start⟩
    | prepare => exact ⟨moveLeftDir_right_of_start,fun _ => moveLeftDir_right_of_start,
        idleDir_right_of_start⟩
    | vote b =>
      dsimp only
      split
      · exact ⟨fun _ => rfl,fun _ _ => rfl,idleDir_right_of_start⟩
      exact ⟨moveLeftDir_right_of_start,fun _ _ => rfl,idleDir_right_of_start⟩
    | run p b =>
      dsimp only
      split
      · exact ⟨moveLeftDir_right_of_start,fun _ _ => rfl,idleDir_right_of_start⟩
      obtain ⟨hi,hw,ho⟩ := A.δ_right_of_start p i (fun a => w (bank a)) (w (data j))
      refine ⟨hi,?_,idleDir_right_of_start⟩
      dsimp only
      apply lanes
      · intro r h
        rw [on_bank]
        exact hw _ h
      · intro h
        rw [on_data]
        exact ho h
      intro h
      rw [on_shadow,adjust,ite_eq_left h]

theorem clean (A : TM j) : Clean (machine A) := by
  intro q i w o _ h
  cases q with
  | run p b => simp only [machine] at h;split at h <;> contradiction
  | vote b =>
    by_cases e : i=Γ.start ∧ o≠Γ.start
    · simp only [machine,ite_eq_left e]
    simp only [machine,ite_eq_right e] at h
    contradiction
  | _ => contradiction

theorem marked (A : TM j) : Reset.marked (machine A) := by
  refine ⟨(by intro h;cases h),?_⟩
  intro q i w o live h
  cases q with
  | run p b => simp only [machine] at h;split at h <;> contradiction
  | vote b =>
    simp only [machine] at h
    split at h
    · next yes => exact yes.1
    contradiction
  | _ => contradiction

theorem off_marker (A : TM j) (q : (machine A).Q) (i : Γ) (w : Fin (j+2) → Γ) :
    ((machine A).δ q i w .start).2.2.1≠Γw.one := by
  cases q with
  | run p b => simp only [machine];split <;> exact (by decide : Γw.blank≠Γw.one)
  | vote b => simp [machine]
  | _ => intro h;cases h

theorem idle (A : TM j) (q : (machine A).Q) (i o : Γ) (w : Fin (j+2) → Γ) :
    ((machine A).δ q i w o).2.2.2.2.2=idleDir o := by
  cases q with
  | run p b | vote b => simp only [machine];split <;> rfl
  | _ => rfl

end
end CoastlineQ.Own.Publish
#print axioms CoastlineQ.Own.Publish.clean
#print axioms CoastlineQ.Own.Publish.marked
#print axioms CoastlineQ.Own.Publish.off_marker
#print axioms CoastlineQ.Own.Publish.idle
