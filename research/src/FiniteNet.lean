import CounterNet

/-!
# Minimum networks for finite truth tables

Shannon expansion gives a network for every table. The two restrictions are
built separately at each step; no polynomial size bound is asserted.
-/

namespace GateSelf

/-- The single output agrees with the table at every input. -/
def IsGraph {n : ℕ} (f : Vec n → F) (C : Net 1 n) : Prop :=
  ∀ x, C.run x 0 = f x

private theorem eval_wire_add {n : ℕ} (a b : Wire n) (x : Vec n) :
    Wire.eval (a + b) x = Wire.eval a x + Wire.eval b x := by
  simp only [Wire.eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- On registers `(b, a, c)`, compute `b * (a + c) + a`. -/
private def selector : Net 1 3 :=
  .gate (Net.src 0) (Net.src 1 + Net.src 2)
    (.done fun _ => Net.src 0 + Net.src (1 : Fin 3).succ)

private theorem selector_eval (v : Vec 3) :
    selector.run v 0 = if v 0 = 0 then v 1 else v 2 := by
  have table : ∀ b a c : F, b * (a + c) + a = if b = 0 then a else c := by decide
  simp only [selector, Net.run, eval_wire_add, Net.src_eval, push_zero, push_succ]
  exact table (v 0) (v 1) (v 2)

private theorem graph_exists {n : ℕ} (f : Vec n → F) :
    ∃ C : Net 1 n, IsGraph f C := by
  induction n with
  | zero =>
    let z : Vec 0 := fun i => Fin.elim0 i
    refine ⟨.done (fun _ => Pi.single 0 (f z)), ?_⟩
    intro x
    have hx : x = z := funext fun i => Fin.elim0 i
    rw [hx]
    simp [Net.run, Wire.eval, Pi.single_apply]
  | succ n ih =>
    obtain ⟨A, hA⟩ := ih (fun y => f (push 0 y))
    obtain ⟨B, hB⟩ := ih (fun y => f (push 1 y))
    -- Run both restrictions on the tail, passing the head to the selector.
    let tail : Fin n → Wire (n + 1) := fun i => Net.src i.succ
    refine ⟨((A.joinBits B).rewire tail).chain (fun _ : Fin 1 => Net.src 0) selector, ?_⟩
    intro x
    rw [Net.chain_eval, Net.run_rewire, Net.join_eval, selector_eval]
    simp only [tail, Net.src_eval]
    let y : Vec n := fun i => x i.succ
    change (if x 0 = 0 then A.run y 0 else B.run y 0) = f x
    rw [hA y, hB y]
    have hx : push (x 0) y = x := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact push_succ (x 0) y i
    have bit : ∀ b : F, b = 0 ∨ b = 1 := by decide
    rcases bit (x 0) with h | h <;> rw [h] at hx <;> simp [h, hx]

/-- Among networks realizing the table, one attains the least gate count. -/
theorem min_graph {n : ℕ} (f : Vec n → F) :
    ∃ C : Net 1 n, IsGraph f C ∧ ∀ D : Net 1 n, IsGraph f D → C.cost ≤ D.cost := by
  classical
  obtain ⟨A, hA⟩ := graph_exists f
  have h : ∃ k : ℕ, ∃ C : Net 1 n, IsGraph f C ∧ C.cost = k :=
    ⟨A.cost, A, hA, rfl⟩
  obtain ⟨C, hC, hc⟩ := Nat.find_spec h
  refine ⟨C, hC, fun D hD => ?_⟩
  rw [hc]
  exact Nat.find_min' h ⟨D, hD, rfl⟩

end GateSelf
