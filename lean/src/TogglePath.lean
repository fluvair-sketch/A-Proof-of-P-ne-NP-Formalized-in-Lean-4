import CrossEndpoint

/-! # Alternating events at one name in a finite pool -/

namespace TogglePath
open scoped Classical

structure Event (I : Type) where
  name : I
  bit : Bool
  pos : ℕ

def Valid {I : Type} (d : I → Bool) : List (Event I) → Prop
  | [] => True
  | e :: l => (d e.name ≠ e.bit) ∧ (∀ f ∈ l, e.pos < f.pos) ∧
      Valid (Function.update d e.name e.bit) l

section
variable {I : Type}

private noncomputable def track (a : I) (l : List (Event I)) : List (Event I) :=
  l.filter fun e => decide (e.name = a)

private theorem track_cons (a : I) (e : Event I) (l : List (Event I)) :
    track a (e :: l) = if e.name = a then e :: track a l else track a l := by
  unfold track
  rw [List.filter_cons]
  by_cases h : e.name = a <;> simp [h]

private theorem sum_lengths (pool : Finset I) (l : List (Event I))
    (inside : ∀ e ∈ l, e.name ∈ pool) :
    (∑ a ∈ pool, (track a l).length) = l.length := by
  induction l with
  | nil => simp [track]
  | cons e l ih =>
    have he := inside e List.mem_cons_self
    have ht := ih (fun f hf => inside f (List.mem_cons_of_mem e hf))
    have step (a : I) : (track a (e :: l)).length =
        (track a l).length + (if e.name = a then 1 else 0) := by
      by_cases h : e.name = a <;> simp [track_cons, h]
    simp only [step, Finset.sum_add_distrib, List.length_cons]
    rw [ht, Finset.sum_ite_eq_of_mem pool e.name (fun _ => (1 : ℕ)) he]

private theorem ordered (d : I → Bool) {l : List (Event I)} (clean : Valid d l) :
    l.Pairwise (fun e f => e.pos < f.pos) := by
  induction l generalizing d with
  | nil => exact .nil
  | cons e l ih =>
    rw [Valid] at clean
    exact List.pairwise_cons.mpr ⟨clean.2.1, ih _ clean.2.2⟩

/-- Prepending the current bit records the condition on the first retained event. -/
private theorem bit_chain (a : I) (d : I → Bool) {l : List (Event I)} (clean : Valid d l) :
    (d a :: (track a l).map Event.bit).IsChain (· ≠ ·) := by
  induction l generalizing d with
  | nil => exact .singleton _
  | cons e l ih =>
    rw [Valid] at clean
    have ht := ih _ clean.2.2
    rw [track_cons]
    by_cases h : e.name = a
    · rw [ite_eq_left h, List.map_cons]
      subst a
      rw [Function.update_self] at ht
      exact .cons_cons clean.1 ht
    · rw [ite_eq_right h]
      rw [Function.update_of_ne (Ne.symm h)] at ht
      exact ht

end

/-- The first `m + 1` occurrences of a sufficiently frequent name alternate in order. -/
theorem extract {I : Type} (pool : Finset I) (m : ℕ) (d : I → Bool) (l : List (Event I))
    (clean : Valid d l) (inside : ∀ e ∈ l, e.name ∈ pool) (long : pool.card * m < l.length) :
    ∃ (a : I) (u : Fin (m + 1) → Event I),
      (∀ i, u i ∈ l) ∧ (∀ i, (u i).name = a) ∧ StrictMono (fun i => (u i).pos) ∧
      ∀ i : Fin m, (u i.castSucc).bit ≠ (u i.succ).bit := by
  have frequent : ∃ a : I, m < (track a l).length := by
    by_contra h
    apply (not_le_of_gt long)
    calc
      l.length = ∑ a ∈ pool, (track a l).length := (sum_lengths pool l inside).symm
      _ ≤ ∑ _a ∈ pool, m := Finset.sum_le_sum fun a _ => le_of_not_gt fun ha => h ⟨a, ha⟩
      _ = pool.card * m := Finset.sum_const_nat (fun _ _ => rfl)
  obtain ⟨a, ha⟩ := frequent
  have pos : (track a l).Pairwise (fun e f => e.pos < f.pos) :=
    (ordered d clean).sublist List.filter_sublist
  have bits : (track a l).IsChain (fun e f => e.bit ≠ f.bit) := by
    simpa only [List.tail_cons, List.isChain_map] using (bit_chain a d clean).tail
  have bound (i : Fin (m + 1)) : i.val < (track a l).length :=
    Nat.lt_of_lt_of_le i.isLt ha
  let u : Fin (m + 1) → Event I := fun i => (track a l)[i.val]'(bound i)
  have selected (i : Fin (m + 1)) : u i ∈ l ∧ (u i).name = a := by
    have hu : u i ∈ track a l := List.getElem_mem (bound i)
    simpa only [track, List.mem_filter, decide_eq_true_eq] using hu
  refine ⟨a, u, fun i => (selected i).1, fun i => (selected i).2, ?_, ?_⟩
  · intro i j hij
    exact List.pairwise_iff_getElem.mp pos i.val j.val (bound i) (bound j) hij
  · intro i
    exact List.isChain_iff_getElem.mp bits i.val (bound i.succ)

end TogglePath
