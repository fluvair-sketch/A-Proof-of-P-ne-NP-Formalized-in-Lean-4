import RowCodec
import Complexitylib.Classes.P.Iterate

namespace RowStart

open Complexity RowCodec PNP.TriangleSimulation

/-- A fixed power of the shifted input length can be written in unary. -/
theorem clock (d : ℕ) : UnaryFn (radius d) := by
  have base := (UnaryFn.length id_mem_FP).add (UnaryFn.const 2)
  induction d with
  | zero => exact UnaryFn.const 1
  | succ d ih =>
    exact (ih.mul base).of_eq fun w => (Nat.pow_succ (w.length + 2) d).symm

private theorem fits (d : ℕ) (hd : 0 < d) (w : List Bool) : w.length ≤ radius d w := by
  have h := Nat.pow_le_pow_right (show 0 < w.length + 2 by omega) (show 1 ≤ d from hd)
  rw [Nat.pow_one] at h
  unfold radius
  omega

/-- The window contains the left blanks, the origin, the input and the right blanks.
The first input bit is at coordinate one, so the lookup in `symbolAt` starts at zero. -/
private theorem split_window {m : ℕ} (seed : Fin 5 → Fin m) (w : List Bool)
    (R : ℕ) (hR : w.length ≤ R) :
    List.ofFn (window (1 + 2 * R) (initial seed w) (-(R : ℤ))) =
      List.replicate R (seed 2) ++ (seed 3 ::
        (w.map (fun b => seed (if b then 1 else 0)) ++ List.replicate (R - w.length) (seed 4))) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_replicate, List.length_cons,
      List.length_map]
    omega
  intro i hi hj
  rw [List.getElem_ofFn]
  change seed (symbolAt w (-(R : ℤ) + (i : ℤ))) = _
  rw [List.length_ofFn] at hi
  by_cases h : i < R
  · have neg (p : ℤ) (hp : p < 0) : symbolAt w p = 2 := by
      cases p with
      | ofNat n => exact False.elim ((not_lt_of_ge (Int.natCast_nonneg n)) hp)
      | negSucc n => rfl
    rw [List.getElem_append_left (by rw [List.length_replicate]; exact h),
      List.getElem_replicate, neg (-(R : ℤ) + (i : ℤ)) (by omega)]
  · rw [← Option.some_inj, ← List.getElem?_eq_getElem hj,
      List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
      show -(R : ℤ) + (i : ℤ) = Int.ofNat (i - R) by
        change -(R : ℤ) + (i : ℤ) = ((i - R : ℕ) : ℤ)
        omega]
    have hk : i - R ≤ R := by omega
    generalize i - R = k at hk ⊢
    cases k with
    | zero => rfl
    | succ j =>
      rw [List.getElem?_cons_succ, symbolAt]
      by_cases hjw : j < w.length
      · rw [List.getElem?_append_left (by rw [List.length_map]; exact hjw),
          List.getElem?_map, List.getElem?_eq_getElem hjw]
        cases w[j]'hjw <;> rfl
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hjw),
          List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
          List.getElem?_eq_getElem (by rw [List.length_replicate]; omega), List.getElem_replicate]

private theorem padding {m : ℕ} (a : Fin m) {n : List Bool → ℕ} (hn : UnaryFn n) :
    (fun w => flat (List.replicate (n w) a)) ∈ FP := by
  have copies (k : ℕ) :
      (List.replicate k true).flatMap (fun _ => symbol a) = flat (List.replicate k a) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons, flat_cons, ih]
  exact mem_FP_of_eq (mem_FP_comp hn.mem_FP (RowCodec.flatMap_mem_FP fun _ => symbol a))
    fun w => copies (n w)

/-- Construct the encoded bottom row of the triangle in polynomial time. -/
theorem start {m : ℕ} (seed : Fin 5 → Fin m) (d : ℕ) (hd : 0 < d) :
    (fun w => flat (List.ofFn (window (1 + 2 * radius d w) (initial seed w)
      (-(radius d w : ℤ))))) ∈ FP := by
  have len : UnaryFn (fun w : List Bool => w.length) := UnaryFn.length id_mem_FP
  have left := padding (seed 2) (clock d)
  have origin := constFn_mem_FP (symbol (seed 3))
  have bits := RowCodec.flatMap_mem_FP (fun b => symbol (seed (if b then 1 else 0)))
  have right := padding (seed 4) ((clock d).sub len)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP left (Cobham.appendFn_mem_FP origin
    (Cobham.appendFn_mem_FP bits right))) fun w => ?_
  rw [split_window seed w (radius d w) (fits d hd w)]
  simp only [flat, List.flatMap_append, List.flatMap_cons, List.flatMap_map]

end RowStart
