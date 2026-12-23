import RowStart
import RowMachine
import Complexitylib.Classes.P.Iterate

/-! # Evaluating one triangular probe in polynomial time -/

namespace RollProbe
open Complexity RowCodec PNP.TriangleSimulation

variable {m : ℕ}

private theorem step_ofFn (op : Fin m → Fin m → Fin m) {n : ℕ}
    (r : Row (Fin m) (n + 1)) :
    RowCodec.step op (List.ofFn r) = List.ofFn (merge op r) := by
  induction n with
  | zero => simp only [List.ofFn_succ, List.ofFn_zero, step_one]
  | succ n ih =>
      let s : Row (Fin m) (n + 1) := fun i => r i.succ
      have head : RowCodec.step op (r 0 :: List.ofFn s) =
          op (r 0) (s 0) :: RowCodec.step op (List.ofFn s) := by
        rw [List.ofFn_succ, step_two]
      rw [List.ofFn_succ, head, ih, List.ofFn_succ]
      rfl

/-- The initial encoding is a width bound for every intermediate row. -/
private theorem length_le (op : Fin m → Fin m → Fin m) (l : List (Fin m)) (t : ℕ) :
    (flat ((RowCodec.step op)^[t] l)).length ≤ (flat l).length := by
  have drop (a : Fin m) (s : List (Fin m)) :
      (RowCodec.step op (a :: s)).length = s.length := by
    induction s generalizing a with
    | nil => rfl
    | cons b s ih => rw [step_two, List.length_cons, ih, List.length_cons]
  induction t generalizing l with
  | zero => exact Nat.le_refl _
  | succ t ih =>
      rw [Function.iterate_succ_apply]
      refine (ih _).trans ?_
      rw [RowCodec.size, RowCodec.size]
      apply Nat.mul_le_mul_right
      cases l with
      | nil => exact Nat.le_refl _
      | cons a l => rw [drop, List.length_cons]; exact Nat.le_succ _

/-- After all merges the machine writes just the code of the apex. -/
private theorem roll (op : Fin m → Fin m → Fin m) {F : List Bool → List Bool}
    (hs : ∀ l, F (flat l) = flat (RowCodec.step op l))
    (t : ℕ) (r : Row (Fin m) (1 + t)) :
    F^[t] (flat (List.ofFn r)) = symbol (shrink op 1 t r 0) := by
  induction t with
  | zero =>
      change flat (List.ofFn (r : Row (Fin m) 1)) = symbol (r 0)
      rw [List.ofFn_succ, List.ofFn_zero, flat_cons, flat_nil, List.append_nil]
  | succ t ih =>
      rw [Function.iterate_succ_apply, hs, step_ofFn op (n := 1 + t) r]
      exact ih (merge op r)

/-- An arbitrary predicate of one fixed probe answer is polynomial-time. -/
theorem probe (c : Probe) (hd : 0 < c.degree) (Q : ℕ → Prop) :
    FPPred (fun w => Q (c.answer w)) := by
  obtain ⟨F, hF, hs⟩ := RowMachine.machine c.table.op
  have hi := RowStart.start c.table.seed c.degree hd
  have ht := ((UnaryFn.const 2).mul (RowStart.clock c.degree)).mem_FP
  have hloop := iterate_mem_FP_along (@flat c.size) (T := RowCodec.step c.table.op)
    hF hi ht hi hs (fun _ => ⟨_, rfl⟩) (by
      intro w l hl t _
      rw [hl]
      exact length_le c.table.op l t)
  have hkey : (fun w => symbol (apex c.table.op (radius c.degree w)
      (initial c.table.seed w))) ∈ FP := by
    refine mem_FP_of_eq hloop fun w => ?_
    rw [List.length_replicate]
    exact roll c.table.op hs (2 * radius c.degree w)
      (window (1 + 2 * radius c.degree w) (initial c.table.seed w) (-(radius c.degree w : ℤ)))
  refine FPPred.of_iff (FPPred.of_bounded_key hkey (L := c.size + 1)
    (fun _ => (RowCodec.width _).le)
    (fun s => ∃ a : Fin c.size, symbol a = s ∧ Q a.val)) ?_
  intro w
  constructor
  · rintro ⟨a, ha, hQ⟩
    rw [symbol_injective ha] at hQ
    exact hQ
  · exact fun hQ => ⟨_, rfl, hQ⟩

end RollProbe
