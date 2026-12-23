import FWReverseImage

/-!
Wire the whole fixed-length native packet.  Its page, count and history
are fixed.  The last two rows select between equal-length alternatives
using separate primary bits.  No nonlinear gate is needed to form the input.
-/
namespace FinalWeave.Reverse
open Complexity KnotRoundTrip.Next Coast.Native
open GateSelf OrthCore
open Feedback.Native (pack)
noncomputable section

variable {m : ℕ} {p r j z : Bits} {A : List Bits}

private def wired (base : Bits) (value : Addr m → Bits) :=
  ∃ a : Fin base.length → Wire (4+m), ∀ u : Addr m,
    SolverImage.mask (fun i => Wire.eval (a i) (data u)) = value u

private theorem append_wired {x y : Bits} {v w : Addr m → Bits}
    (a : wired x v) (b : wired y w) : wired (x ++ y) (fun u => v u ++ w u) := by
  obtain ⟨f, hf⟩ := a
  obtain ⟨g, hg⟩ := b
  unfold wired
  rw [List.length_append]
  refine ⟨Fin.append f g, fun u => ?_⟩
  dsimp only
  rw [← hf u, ← hg u]
  simp only [SolverImage.mask, List.ofFn_add, Fin.append_left', Fin.append_right]

/-- One bit of a row is constant, a primary bit, or its complement. -/
private theorem pin (m : ℕ) (i : Fin 2) (lo hi : Bool) :
    ∃ a : Wire (4+m), ∀ u : Addr m, decide (Wire.eval a (data u) = 1) =
      if decide (u.1 i ≠ 0) then hi else lo := by
  let v : Wire (4+m) := Net.src (Fin.castAdd m (Fin.castAdd 2 i))
  have hv (u : Addr m) : Wire.eval v (data u) = u.1 i := by simp [v, data]
  cases lo <;> cases hi
  · exact ⟨0, fun u => by simp [Wire.eval]⟩
  · refine ⟨v, fun u => ?_⟩
    rw [hv]
    exact (by decide : ∀ t : F, decide (t = 1) =
      if decide (t ≠ 0) then true else false) (u.1 i)
  · refine ⟨Wire.unit 0 + v, fun u => ?_⟩
    have add (a b : Wire (4+m)) : Wire.eval (a+b) (data u) =
        Wire.eval a (data u) + Wire.eval b (data u) := by
      simp only [Wire.eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [add, Wire.eval_unit, push_zero, hv]
    exact (by decide : ∀ t : F, decide (1+t = 1) =
      if decide (t ≠ 0) then false else true) (u.1 i)
  · exact ⟨Wire.unit 0, fun u => by simp⟩

private theorem lane (m : ℕ) (i : Fin 2) (x y : Bits) (eq : x.length = y.length) :
    wired x (fun u : Addr m => if decide (u.1 i ≠ 0) then y else x) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨fun _ => 0, fun u => by simp [SolverImage.mask]⟩
    | cons => simp at eq
  | cons lo x ih =>
    cases y with
    | nil => simp at eq
    | cons hi y =>
      obtain ⟨a, ha⟩ := pin m i lo hi
      obtain ⟨f, hf⟩ := ih y (by simpa using eq)
      refine ⟨Fin.cons a f, fun u => ?_⟩
      simp only [SolverImage.mask, List.length_cons, List.ofFn_succ, Fin.cons_zero,
        Fin.cons_succ, ha]
      have rest := hf u
      dsimp only [SolverImage.mask] at rest
      rw [rest]
      split <;> rfl

private theorem fixed (m : ℕ) (x : Bits) : wired x (fun _ : Addr m => x) := by
  simpa using lane m 0 x x rfl

private theorem layout (p : Bits) (A : List Bits) (r j z : Bits) (x y : Bool) :
    pack p (Parity.board A r j z x y) =
      delimit p ++ (delimit (List.replicate (A.length+2) true) ++
        (A.flatten ++ ((if x then r else z) ++ (if y then j else z)))) := by
  simp only [pack, pair, Parity.board, List.length_append, List.length_cons, List.length_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem ports (w : Parity.Window p A r j z) (m : ℕ) :
    let n := (pack p (Parity.board A r j z false false)).length
    ∃ a : Fin n → Wire (4+m), ∀ u : Addr m,
      SolverImage.mask (fun i => Wire.eval (a i) (data u)) =
        pack p (Parity.board A r j z (decide (u.1 0 ≠ 0)) (decide (u.1 1 ≠ 0))) := by
  have width := w.typed z w.repeatRow
  have left := lane m 0 z r (width.trans w.left.symm)
  have right := lane m 1 z j (width.trans w.right.symm)
  change wired (pack p (Parity.board A r j z false false)) (fun u : Addr m =>
    pack p (Parity.board A r j z (decide (u.1 0 ≠ 0)) (decide (u.1 1 ≠ 0))))
  simp only [layout]
  exact append_wired (fixed m (delimit p))
    (append_wired (fixed m (delimit (List.replicate (A.length+2) true)))
      (append_wired (fixed m A.flatten) (append_wired left right)))

end
end FinalWeave.Reverse
#print axioms FinalWeave.Reverse.ports
