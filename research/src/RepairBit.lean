import LossPalette

/-! # One bit is enough to keep a verified return alive

The bit says 'a verified return is in slot zero'. Rejection or an
answer in a different slot gives zero. The selector need not send its
whole witness to the table, nor is it given the pending deletion.
-/
namespace RepairBit
open LossPalette
variable {C I X : Type}

def rule (flag : C → Bool) (a b : I) (c : C) := if flag c then b else a

theorem avoids (flag : C → Bool) (a b : I) (ne : a ≠ b) (c : C) (i : I)
    (sig : flag c = true ↔ i=a) : rule flag a b c ≠ i := by
  unfold rule;split
  · intro e;subst i;exact ne ((sig.mp ‹_›).symm)
  · intro e;exact ‹¬ flag c=true› (sig.mpr e.symm)

/-- If the indicated table fails, there is an actual first loss at the
fallback slot a. Every member of the batch missed this one live state.
The batch could itself implement a search with arbitrary verified retries. -/
theorem joint_miss (w : Run C I X) (a b : I) (ne : a≠b) (flag : C → Bool)
    (hit : X → I → Prop)
    (sound : ∀ x i, hit x i → (w.showNode x).alive i)
    (account : ∀ x, flag (w.showNode x).color = true ↔ hit x a)
    (fail : ¬ w.wins (rule flag a b)) :
    ∃ t, first w (rule flag a b) t ∧ sole (w.showNode (w.trace (rule flag a b) t)) a ∧
      ∀ i, ¬hit (w.trace (rule flag a b) t) i := by
  obtain ⟨t,f,unique⟩ := critical w (rule flag a b) fail
  let x := w.trace (rule flag a b) t
  have no : ¬ hit x a := by
    intro yes
    have e := (unique.2 a).mp (sound x a yes)
    have tag := (account x).mpr yes
    change a = rule flag a b (w.showNode x).color at e
    rw [rule,ite_eq_left tag] at e;exact ne e
  have tag : flag (w.showNode x).color ≠ true := fun eq => no ((account x).mp eq)
  have eq : rule flag a b (w.showNode x).color = a := ite_eq_right tag
  change sole (w.showNode x) (rule flag a b (w.showNode x).color) at unique
  rw [eq] at unique
  refine ⟨t,f,unique,fun i ok => ?_⟩
  have e := (unique.2 i).mp (sound x i ok)
  subst i;exact no ok

/-- One universal verified repair rules out failure of this particular
policy; no need to optimize over all tables. -/
theorem protects (w : Run C I X) (a b : I) (ne : a≠b) (flag : C → Bool)
    (hit : X → I → Prop) (sound : ∀ x i, hit x i → (w.showNode x).alive i)
    (account : ∀ x, flag (w.showNode x).color = true ↔ hit x a)
    (complete : ∀ x, sole (w.showNode x) a → hit x a) :
    w.wins (rule flag a b) := by
  by_contra no
  obtain ⟨_,_,only,miss⟩ := joint_miss w a b ne flag hit sound account no
  exact miss a (complete _ only)
end RepairBit
