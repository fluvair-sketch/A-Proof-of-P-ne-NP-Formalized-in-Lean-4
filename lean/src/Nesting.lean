import RewriteGate

/-! # Compile a comparison into repeated antithetical reads of comparisons

Every generation uses precisely the same gate alphabet and the same bank.
There is no request for a new absolute reference at greater depth.
-/
namespace Nesting
open Calibrate RewriteGate
variable {I : Type}

abbrev Alloc (I : Type) := (g : Gate I) → Spare g

def expand (pick : Alloc I) : ℕ → Gate I → List (Gate I)
  | 0,g => [g]
  | n+1,g =>
    let u := expand pick n (a (pick g))
    let v := expand pick n (b (pick g))
    (u++v)++(u++v)

def flat (pick : Alloc I) (n : ℕ) (g : Gate I) :=
  let u := expand pick n (a (pick g))
  let v := expand pick n (b (pick g))
  (u++u)++(v++v)

theorem size (pick : Alloc I) (n : ℕ) (g : Gate I) :
    (expand pick n g).length = 4^n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp only [expand,List.length_append,ih,Nat.pow_succ];omega

theorem same (pick : Alloc I) (n : ℕ) (g : Gate I) :
    (expand pick (n+1) g).Perm (flat pick n g) := by
  let u := expand pick n (a (pick g))
  let v := expand pick n (b (pick g))
  change ((u++v)++(u++v)).Perm ((u++u)++(v++v))
  simpa only [List.append_assoc] using
    (List.Perm.append_left u (List.Perm.append_right v (List.perm_append_comm (l₁:=v) (l₂:=u))))

variable [DecidableEq I]

theorem split (p : Calibrate.Vector I) (l r : List (Gate I)) :
    play p (l++r) = play (play p l) r := List.foldl_append

theorem unfolds (pick : Alloc I) (n : ℕ) (g : Gate I) (p : Calibrate.Vector I) :
    play p (expand pick n g) = step p g := by
  induction n generalizing g p with
  | zero => rfl
  | succ n ih =>
    simp only [expand,split,ih]
    exact implements (pick g) p

theorem flat_id (pick : Alloc I) (n : ℕ) (g : Gate I) (p : Calibrate.Vector I) :
    play p (flat pick n g) = p := by
  simp only [flat,split,unfolds,back]

theorem physical_gate (pick : Alloc I) (n : ℕ) (g : Gate I)
    {e : Rectangle.Cell} {z : Bank I} (h : ready e z) :
    pages (path e z (expand pick n g)) = step (pages z) g ∧
    pages (path e z (flat pick n g)) = pages z := by
  rw [project h,project h,unfolds,flat_id];exact ⟨rfl,rfl⟩

/-- There is always a spare in a bank of four. This existence result does
not require any condition on the initial pages or the past gate choices. -/
theorem room (g : Gate (Fin 4)) : Nonempty (Spare g) := by
  have free : ∀ i j k : Fin 4, ∃ x : Fin 4, x≠i ∧ x≠j ∧ x≠k := by decide
  obtain ⟨x,h,l,r⟩ := free g.dst g.left g.right
  exact ⟨⟨x,h,l,r⟩⟩

noncomputable def four : Alloc (Fin 4) := fun g => Classical.choice (room g)
end Nesting
