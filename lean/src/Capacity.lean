import Sketch

/-! # Exact capacity of retaining the future in a shared record

Use at least two labels but fewer labels than marked positions. This
counts bits of the shared summary, NOT total working space or running
time. The lookup table is allowed to be different for every final word.
-/
namespace Capacity
open Sketch
noncomputable section

variable {n c a : ℕ}

def Works (n c a : ℕ) := ∃ E : Code n (Trace a) (Fin c), ¬ clash E

theorem lower (few : c < n) (ok : Works n c a) : n - c + 1 ≤ a := by
  obtain ⟨E,free⟩ := ok
  by_contra! small
  have le : a+c ≤ n := by omega
  by_cases eq : a=0
  · exact free (missing_bit E (by rw [Fintype.card_fin];omega))
  · have : Nonempty (Fin a) := ⟨⟨0,by omega⟩⟩
    have : Nontrivial (Trace a) := inferInstanceAs (Nontrivial (Fin a → Bool))
    apply free
    apply saturated
    simp only [Trace,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_add]
    exact Nat.pow_le_pow_right (by decide) le

/-- Keep c−1 private slots, plus one indicating the complement of the
first slot. The shared bits say which later moves match the first bit. -/
theorem upper (many : 2 ≤ c) (few : c < n) (room : n - c + 1 ≤ a) : Works n c a := by
  let head : Fin n := ⟨0,by omega⟩
  let save (x : Trace n) : Trace a := fun i =>
    if h : c-1+i.val < n then x ⟨c-1+i.val,h⟩ ^^ x head else false
  let lab (x : Trace n) (i : Fin n) : Fin c :=
    if h : i.val < c-1 then ⟨i.val,by omega⟩
    else if save x ⟨i.val-(c-1),by omega⟩ then ⟨c-1,by omega⟩ else ⟨0,by omega⟩
  have causal (x y) (e : save x = save y) (i) (_ : ∀ j < i, x j = y j) : lab x i = lab y i := by
    unfold lab
    rw [e]
  let decode (x : Trace n) (j : Fin c) :=
    if j.val = c-1 then !x head else x ⟨j.val,by omega⟩
  have hit (x : Trace n) (i : Fin n) : decode x (lab x i) = x i := by
    by_cases h : i.val < c-1
    · simp [lab,h,decode,h.ne]
    · have sum : c-1+(i.val-(c-1)) = i.val := by omega
      have fit : c-1+(i.val-(c-1)) < n := by omega
      have key : save x ⟨i.val-(c-1),by omega⟩ = (x i ^^ x head) := by
        unfold save
        rw [dite_eq_left fit]
        exact congrArg (fun z => x z ^^ x head) (Fin.ext sum)
      unfold lab
      rw [dite_eq_right h,key]
      split
      next e =>
        unfold decode
        rw [ite_eq_left (show c-1=c-1 from rfl)]
        exact (by decide : ∀ u v : Bool, (u ^^ v) = true → (!v) = u) _ _ e
      next e =>
        unfold decode
        rw [ite_eq_right (show 0 ≠ c-1 by omega)]
        exact (by decide : ∀ u v : Bool, ¬ (u ^^ v) = true → v = u) (x i) (x head) e
  refine ⟨⟨save,lab,causal⟩,?_⟩
  rintro ⟨x,i,j,h,ne⟩
  exact ne ((hit x i).symm.trans ((congrArg (decode x) h).trans (hit x j)))

theorem exact (many : 2 ≤ c) (few : c < n) : Works n c a ↔ n-c+1 ≤ a :=
  ⟨lower few,upper many few⟩

/-- If the lookup depends *only* on the shared record, the record must
already distinguish every trace. -/
theorem fixed {A C : Type} (E : Code n A C) (read : A → C → Bool)
    (ok : ∀ x i, read (E.save x) (E.label x i) = x i) : Function.Injective E.save := by
  intro x y e
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := E.causal _ _ e i ih
    exact (ok x i).symm.trans (by rw [e,h,ok])
end
end Capacity
