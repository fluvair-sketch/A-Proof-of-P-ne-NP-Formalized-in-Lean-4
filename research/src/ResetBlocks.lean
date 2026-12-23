import Capacity

/-! # Two words which leave a prepared finite-state reader unchanged

The simultaneous choice of a power is independent of the transition maps
or the entering state. Separate readers of different sizes can be padded
or taken in product. The formulas use the same power for zero runs and for
the whole block ending with one.
-/
namespace ResetBlocks
open PNP.PrefixLanguage (Word)
variable {X : Type}

def Powers (X : Type) (h : ℕ) := ∀ f : X → X, ∀ x, f^[h] (f^[h] x) = f^[h] x

/-- Simultaneous idempotence by repetition of the entire power table. -/
theorem common (X : Type) [Fintype X] : ∃ h, 0 < h ∧ Powers X h := by
  classical
  let Y := (X → X) → X → X
  let n := Fintype.card Y
  let p (i : Fin (n+1)) : Y := fun f => f^[i.val]
  have collide : ∃ i j, i < j ∧ p i = p j := by
    by_contra! no
    have inj : Function.Injective p := by
      intro i j e
      rcases lt_trichotomy i j with le|le|le
      · exact (no i j le e).elim
      · exact le
      · exact (no j i le e.symm).elim
    have le := Fintype.card_le_of_injective p inj
    rw [Fintype.card_fin] at le
    exact Nat.not_succ_le_self _ le
  obtain ⟨i,j,lt,e⟩ := collide
  let d := j.val-i.val
  have pos : 0 < d := Nat.sub_pos_of_lt lt
  have same (f : X → X) (t : ℕ) (le : i.val ≤ t) : f^[t+d] = f^[t] := by
    have r : f^[i.val] = f^[j.val] := congrFun e f
    rw [show t+d=t-i.val+j.val by unfold d; omega,Function.iterate_add,← r,
      ← Function.iterate_add,Nat.sub_add_cancel le]
  let h := (i.val+1)*d
  have base : i.val+1 ≤ h := Nat.le_mul_of_pos_right _ pos
  refine ⟨h,by omega,?_⟩
  intro f x
  have repeatStep (l : ℕ) : f^[h+l*d] = f^[h] := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.succ_mul,← Nat.add_assoc,same f (h+l*d) (by omega),ih]
  rw [← Function.iterate_add_apply]
  exact congrFun (repeatStep (i.val+1)) x

def act (M : X → Bool → X) (w : Word) (x : X) := w.foldl M x

theorem append (M : X → Bool → X) (u v : Word) (x : X) :
    act M (u++v) x = act M v (act M u x) := List.foldl_append

def copies (p : Word) : ℕ → Word
  | 0 => []
  | n+1 => p ++ copies p n

theorem power (M : X → Bool → X) (p : Word) (h : ℕ) (x : X) :
    act M (copies p h) x = (act M p)^[h] x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [copies,append,ih,Function.iterate_succ_apply]

def Z (h : ℕ) := copies [false] h
def P (h : ℕ) := Z h ++ [true]
def prepare (h : ℕ) := copies (P h) h ++ Z h
def loop (h : ℕ) (b : Bool) := if b then [true] ++ copies (P h) (h-1) ++ Z h
  else copies (Z h) (h+1)

theorem reset {h : ℕ} (pos : 0 < h) (fixed : Powers X h) (M : X → Bool → X) (x : X) (b : Bool) :
    act M (prepare h ++ loop h b) x = act M (prepare h) x := by
  have zz (y) : act M (Z h) (act M (Z h) y) = act M (Z h) y := by
    simp only [Z,power];exact fixed _ y
  have pp (y) : act M (copies (P h) h) (act M (copies (P h) h) y) = act M (copies (P h) h) y := by
    simp only [power];exact fixed _ y
  cases b
  · rw [append,loop,ite_eq_right (by decide),power]
    have f : act M (Z h) (act M (prepare h) x) = act M (prepare h) x := by
      rw [prepare,append,zz]
    exact Function.iterate_fixed f _
  · have form : prepare h ++ loop h true = copies (P h) h ++ (copies (P h) h ++ Z h) := by
      have s : copies (P h) h = (Z h ++ [true]) ++ copies (P h) (h-1) := by
        have fact := show copies (P h) ((h-1)+1) = P h ++ copies (P h) (h-1) from rfl
        rw [Nat.sub_add_cancel pos] at fact;exact fact
      simp only [prepare,loop,ite_true,List.append_assoc]
      exact congrArg (fun a => copies (P h) h ++ a) (by
        rw [s];simp only [List.append_assoc])
    rw [form,append,append,pp,prepare,append]
end ResetBlocks
