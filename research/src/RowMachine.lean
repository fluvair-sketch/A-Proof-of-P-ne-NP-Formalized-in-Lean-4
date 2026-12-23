import RowCodec
import Complexitylib.Classes.P.Iterate

/-! A left-to-right polynomial-time pass over an encoded row. -/
namespace RowMachine
open Complexity RowCodec PNP.TriangleSimulation

noncomputable section
variable {m : ℕ} (op : Fin m → Fin m → Fin m)

/-- The first component stores the output so far, the second the unread suffix. -/
private def tick (w : List Bool) : List Bool :=
  pair (pairFst w ++ block op (pairSnd w)) ((pairSnd w).drop (m + 1))

private theorem tick_pair (u v : List Bool) :
    tick op (pair u v) = pair (u ++ block op v) (v.drop (m + 1)) := by
  simp only [tick, pairFst_pair, pairSnd_pair]

private theorem tick_fp : tick op ∈ FP := by
  have h := mem_FP_comp pairSnd_mem_FP (block_fp op)
  exact mem_FP_pair (Cobham.appendFn_mem_FP pairFst_mem_FP h)
    (drop_mem_FP pairSnd_mem_FP (UnaryFn.const (m + 1)))

private theorem run_fp :
    (fun z : List Bool => (tick op)^[z.length] (pair [] z)) ∈ FP := by
  have hi : (fun z : List Bool => pair [] z) ∈ FP :=
    mem_FP_pair (constFn_mem_FP []) id_mem_FP
  refine iterate_mem_FP_of_step_le (tick_fp op) hi id_mem_FP (2 * (m + 1)) ?_
  intro z n _
  -- Even on malformed input, every reachable state is a canonical pair.
  have hp : ∃ u v, (tick op)^[n] (pair [] z) = pair u v := by
    cases n with
    | zero => exact ⟨[], z, rfl⟩
    | succ n =>
      rw [Function.iterate_succ_apply']
      unfold tick
      exact ⟨_, _, rfl⟩
  obtain ⟨u, v, he⟩ := hp
  rw [Function.iterate_succ_apply', he, tick_pair, pair_length, pair_length,
    List.length_append, List.length_drop]
  have hv := block_length op v
  omega

private theorem block_step (a : Fin m) (l : List (Fin m)) :
    block op (flat (a :: l)) ++ flat (RowCodec.step op l) =
      flat (RowCodec.step op (a :: l)) := by
  cases l with
  | nil => simp only [block_one, RowCodec.step, List.nil_append]
  | cons b l =>
    simpa only [block_two, RowCodec.step] using
      (flat_cons (op a b) (RowCodec.step op (b :: l))).symm

/-- Once all symbols have been processed, any surplus rounds are idle. -/
private theorem finish (l : List (Fin m)) (u : List Bool) (n : ℕ) (hn : l.length ≤ n) :
    (tick op)^[n] (pair u (flat l)) = pair (u ++ flat (RowCodec.step op l)) [] := by
  induction n generalizing l u with
  | zero =>
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst l
    simp only [Function.iterate_zero_apply, RowCodec.step, flat_nil, List.append_nil]
  | succ n ih =>
    rw [Function.iterate_succ_apply, tick_pair]
    cases l with
    | nil =>
      simpa only [flat_nil, block_nil, List.append_nil, List.drop_nil] using
        ih [] u (Nat.zero_le n)
    | cons a l =>
      have hd : (flat (a :: l)).drop (m + 1) = flat l := by
        rw [flat_cons, ← width a, List.drop_left]
      have hl : l.length ≤ n := Nat.le_of_succ_le_succ hn
      rw [hd, ih l _ hl, List.append_assoc, block_step]

end

/-- A single polynomial-time string function computes the adjacent products
of every row over the fixed alphabet. -/
theorem machine {m : ℕ} (op : Fin m → Fin m → Fin m) :
    ∃ F ∈ FP, ∀ l : List (Fin m), F (flat l) = flat (RowCodec.step op l) := by
  refine ⟨_, mem_FP_comp (run_fp op) pairFst_mem_FP, ?_⟩
  intro l
  have h : l.length ≤ (flat l).length := by
    rw [RowCodec.size]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  change pairFst ((tick op)^[(flat l).length] (pair [] (flat l))) = _
  rw [finish op l [] _ h, pairFst_pair, List.nil_append]

end RowMachine
