import OrderedFrame

/-! # Reading and exporting the gates in execution order -/

namespace ActualTrace
open GateSelf

/-- The actual AND signals, indexed from the first gate to the last. -/
def gates {n o : ℕ} (C : Net o n) (x : Vec n) : Vec C.cost :=
  fun i => C.signal i.val x

/-- Drop the coefficient of the newest register, retaining the constant. -/
private def oldPart {n : ℕ} (a : Wire (n + 1)) : Wire n :=
  push (a 0) (fun i : Fin n => a i.succ.succ)

private theorem eval_push {n : ℕ} (a : Wire (n + 1)) (v : F) (x : Vec n) :
    Wire.eval a (push v x) = Wire.eval (oldPart a) x + a (0 : Fin (n + 1)).succ * v := by
  simp only [Wire.eval, oldPart, Fin.sum_univ_succ, push_zero, push_succ]
  ac_rfl

/-- Each output is affine in the inputs and the ordered signals of this network. -/
theorem readout {n o : ℕ} (C : Net o n) (j : Fin o) :
    ∃ a : Wire n, ∃ b : Vec C.cost, ∀ x,
      C.run x j = Wire.eval a x + ∑ i, b i * gates C x i := by
  induction C with
  | done out =>
    refine ⟨out j, fun _ => 0, ?_⟩
    intro x
    simp [Net.run]
  | @gate n l r more ih =>
    obtain ⟨a, b, h⟩ := ih
    let v (x : Vec n) := Wire.eval l x * Wire.eval r x
    refine ⟨oldPart a, push (a (0 : Fin (n + 1)).succ) b, ?_⟩
    intro x
    have hzero : gates (.gate l r more) x (0 : Fin (more.cost + 1)) = v x := rfl
    have hsucc (i : Fin more.cost) :
        gates (.gate l r more) x i.succ = gates more (push (v x) x) i := rfl
    change more.run (push (v x) x) j = Wire.eval (oldPart a) x +
      ∑ i : Fin (more.cost + 1),
        push (a (0 : Fin (n + 1)).succ) b i * gates (.gate l r more) x i
    rw [h, eval_push, Fin.sum_univ_succ]
    simp only [push_zero, push_succ, hzero, hsucc, add_assoc]

/-- Separate the entire gate sequence from its terminal output wires. -/
private theorem split_outputs {n o : ℕ} (C : Net o n) :
    ∃ k, ∃ p : Head n k, ∃ out : Fin o → Wire k, C = p.plug (.done out) := by
  induction C with
  | @done n out => exact ⟨n, .stop, out, rfl⟩
  | gate l r more ih =>
    obtain ⟨k, p, out, rfl⟩ := ih
    exact ⟨k, .more l r p, out, rfl⟩

/-- Keep every gate and replace just the output wires by register projections. -/
theorem export_all {n o : ℕ} (C : Net o n) :
    ∃ D : Net C.cost n, D.cost = C.cost ∧ ∀ x, D.run x = gates C x := by
  obtain ⟨k, p, out, rfl⟩ := split_outputs C
  choose reg hreg using fun i : Fin (p.plug (.done out)).cost =>
    p.prior_gate (.done out) i.val (by simpa [Net.cost] using i.isLt)
  refine ⟨p.plug (.done (fun i => Wire.unit (reg i).succ)), ?_, ?_⟩
  · simp only [Head.cost_plug, Net.cost]
  · intro x
    rw [Head.run_plug]
    funext i
    change Wire.eval (Wire.unit (reg i).succ) (p.run x) = _
    rw [Wire.eval_unit, push_succ]
    exact hreg i x

end ActualTrace
