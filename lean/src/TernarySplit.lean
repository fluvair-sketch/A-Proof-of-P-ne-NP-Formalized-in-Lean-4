import ContextEndpoint

/-! # A fixed degree-one ternary probe against the two marked positions

This test is on the public formula-prefix wire; it is NOT supplied a
witness, a context, a graph, or a run index. It works for every formula
when the two prefixes differ in length by 2 (or by any nonmultiple of 3).
-/
namespace TernarySplit
open PNP.TriangleSimulation LivePairs

def clock : Probe where
  degree := 1
  size := 3
  table := {
    op := fun a _ => ⟨(a.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    seed := fun _ => ⟨0,by decide⟩
  }

private theorem ticks (s : ℕ) (a : Fin 3) :
    (shrink clock.table.op 1 s (fun _ => a) 0).val = (a.val+s)%3 := by
  induction s generalizing a with
  | zero => exact (Nat.mod_eq_of_lt a.isLt).symm
  | succ s ih =>
    refine (ih (clock.table.op a a)).trans ?_
    change ((a.val+1)%3+s)%3 = (a.val+(s+1))%3
    rw [Nat.mod_add_mod,Nat.add_assoc,Nat.add_comm 1 s]

theorem value (w : Word) : clock.answer w = 2*(w.length+2)%3 := by
  refine (ticks (2*radius 1 w) ⟨0,by decide⟩).trans ?_
  simp only [radius,Nat.pow_one,Nat.zero_add]

theorem detects {x p q : Word} (eq : view 3 (x,p) = view 3 (x,q)) :
    p.length % 3 = q.length % 3 := by
  have mem : clock ∈ inventory 3 := mem_inventory.mpr (by decide)
  obtain ⟨pick,h⟩ := signature_component mem
  have e : clock.answer (Complexity.pair x p) = clock.answer (Complexity.pair x q) :=
    (h _).symm.trans ((congrArg pick eq).trans (h _))
  rw [value,value,Complexity.pair_length,Complexity.pair_length] at e
  omega

theorem separates (x : Word) (k : ℕ) (high : 3 ≤ k) :
    view k (x,[false,false,false]) ≠ view k (x,[false,false,false,false,false]) := by
  intro h
  exact (by decide : (3:ℕ)%3 ≠ 5%3) (detects (lower high h))

theorem exact_threshold (x : Word)
    (old : view 2 (x,[false,false,false]) = view 2 (x,[false,false,false,false,false])) (k : ℕ) :
    view k (x,[false,false,false]) = view k (x,[false,false,false,false,false]) ↔ k ≤ 2 := by
  refine ⟨?_,fun le => lower le old⟩
  intro eq
  by_contra h
  exact separates x k (by omega) eq
end TernarySplit
