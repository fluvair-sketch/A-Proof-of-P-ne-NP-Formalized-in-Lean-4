import PositiveTest

namespace IndexProbe
open PNP.TriangleSimulation

private abbrev State (i : ℕ) := Fin (i + 3) × Bool × Bool

private def mark (b : Bool) (s : Fin 5) : Bool :=
  decide (s = if b then 1 else 0)

private theorem mark_at (i : ℕ) (b : Bool) (w : Word) :
    mark b (symbolAt w ((i + 1 : ℕ) : Int)) = true ↔ w[i]? = some b := by
  change mark b (symbolAt w (.ofNat (i + 1))) = true ↔ _
  rw [symbolAt]
  cases w[i]? with
  | none => cases b <;> decide
  | some c => cases b <;> cases c <;> decide

private theorem origin (w : Word) (a : Int) : symbolAt w a = 3 ↔ a = 0 := by
  cases a with
  | negSucc n => rw [symbolAt]; exact iff_of_false (by decide) (by omega)
  | ofNat n =>
    cases n with
    | zero => exact iff_of_true rfl rfl
    | succ j =>
      rw [symbolAt]
      refine iff_of_false ?_ (by change ((j + 1 : ℕ) : Int) ≠ 0; omega)
      split <;> decide

private def seed (i : ℕ) (b : Bool) (s : Fin 5) : State i :=
  (⟨if s = 3 then 0 else i + 2, by split <;> omega⟩, mark b s, false)

private def combine (i : ℕ) (u v : State i) : State i :=
  (⟨min (i + 2) (u.1.val + 1), by omega⟩, v.2.1,
   decide (u.2.2 = true ∨ v.2.2 = true ∨ u.1.val = i ∧ v.2.1 = true))

private def age (i t : ℕ) (a : Int) : Fin (i + 3) :=
  ⟨if a = 0 then min (i + 2) t else i + 2, by split <;> omega⟩

private theorem age_eq (i t : ℕ) (a : Int) :
    (age i t a).val = i ↔ a = 0 ∧ t = i := by
  simp only [age]
  split <;> omega

/-- State for the interval [a, a+t]: origin age, last symbol test, and hit. -/
private def cell (i : ℕ) (b : Bool) (w : Word) (t : ℕ) (a : Int) : State i :=
  (age i t a, mark b (symbolAt w (a + t)),
   decide (a ≤ 0 ∧ (i : Int) + 1 ≤ a + t ∧ w[i]? = some b))

private theorem start (i : ℕ) (b : Bool) (w : Word) :
    initial (seed i b) w = cell i b w 0 := by
  funext a
  simp [initial, seed, cell, age, origin]
  omega

private theorem advance (i : ℕ) (b : Bool) (w : Word) (t : ℕ) (a : Int) :
    combine i (cell i b w t a) (cell i b w t (a + 1)) = cell i b w (t + 1) a := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)
  · simp only [combine, cell, age]
    split <;> omega
  · simp only [combine, cell]
    rw [show a + 1 + (t : Int) = a + ((t + 1 : ℕ) : Int) by omega]
  · apply Bool.eq_iff_iff.mpr
    simp only [combine, cell, decide_eq_true_eq, age_eq]
    constructor
    · rintro (⟨ha, hi, hb⟩ | ⟨ha, hi, hb⟩ | ⟨⟨ha, ht⟩, hb⟩)
      · exact ⟨ha, by omega, hb⟩
      · exact ⟨by omega, by omega, hb⟩
      · rw [show a + 1 + (t : Int) = ((i + 1 : ℕ) : Int) by omega, mark_at] at hb
        exact ⟨by omega, by omega, hb⟩
    · rintro ⟨ha, hi, hb⟩
      by_cases hl : (i : Int) + 1 ≤ a + t
      · exact Or.inl ⟨ha, hl, hb⟩
      by_cases hr : a + 1 ≤ 0
      · exact Or.inr (Or.inl ⟨hr, by omega, hb⟩)
      refine Or.inr (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩)
      rw [show a + 1 + (t : Int) = ((i + 1 : ℕ) : Int) by omega, mark_at]
      exact hb

private theorem rows (i : ℕ) (b : Bool) (w : Word) (n u t : ℕ) (a : Int) :
    shrink (combine i) n u (window (n + u) (cell i b w t) a) =
      window n (cell i b w (t + u)) a := by
  induction u generalizing t with
  | zero => rfl
  | succ u ih =>
    have hm : merge (combine i) (window (n + u + 1) (cell i b w t) a) =
        window (n + u) (cell i b w (t + 1)) a := by
      funext j
      change combine i (cell i b w t (a + (j.val : Int)))
        (cell i b w t (a + ((j.val + 1 : ℕ) : Int))) = _
      rw [show a + ((j.val + 1 : ℕ) : Int) = a + (j.val : Int) + 1 by omega]
      exact advance i b w t _
    change shrink (combine i) n u
      (merge (combine i) (window (n + u + 1) (cell i b w t) a)) = _
    rw [hm, ih, show t + 1 + u = t + (u + 1) by omega]

private theorem hit (i : ℕ) (b : Bool) (w : Word) :
    (apex (combine i) (radius 1 w) (initial (seed i b) w)).2.2 = true ↔
      w[i]? = some b := by
  unfold apex
  rw [start, rows]
  simp only [window, cell, radius, pow_one, Fin.val_zero, decide_eq_true_eq]
  constructor
  · exact fun h => h.2.2
  · intro h
    have hl : i < w.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at h
      cases h
    exact ⟨by omega, by omega, h⟩

theorem lookup (i : ℕ) (b : Bool) : ∃ c : Probe, c.degree = 1 ∧
    c.size ≤ 16 * (i + 2) ∧ 0 < c.size ∧ ∀ x y : Word, c.answer x = c.answer y →
      (x[i]? = some b ↔ y[i]? = some b) := by
  let e := Fintype.equivFin (State i)
  let T : BinaryTable (Fintype.card (State i)) :=
    ⟨fun a d => e (combine i (e.symm a) (e.symm d)), fun s => e (seed i b s)⟩
  have hom (a d : State i) : T.op (e a) (e d) = e (combine i a d) := by
    change e (combine i (e.symm (e a)) (e.symm (e d))) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  let c : Probe := ⟨1, Fintype.card (State i), T⟩
  have size : c.size = (i + 3) * 4 := by
    change Fintype.card (State i) = _
    simp [State, Fintype.card_prod]
  refine ⟨c, rfl, by omega, by omega, ?_⟩
  have ans (w : Word) : c.answer w =
      (e (apex (combine i) (radius 1 w) (initial (seed i b) w))).val :=
    congrArg Fin.val (apex_map (combine i) T.op e hom (radius 1 w) (initial (seed i b) w))
  intro x y h
  rw [ans, ans] at h
  have hs := e.injective (Fin.ext h)
  rw [← hit i b x, ← hit i b y, hs]

private theorem word_ext (x y : Word)
    (h : ∀ i : ℕ, i ≤ x.length → ∀ b : Bool, x[i]? = some b ↔ y[i]? = some b) :
    x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b ys =>
      have bad : (none : Option Bool) = some b := (h 0 (Nat.zero_le _) b).mpr rfl
      cases bad
  | cons b xs ih =>
    have head := (h 0 (Nat.zero_le _) b).mp rfl
    cases y with
    | nil => cases head
    | cons c ys =>
      have hc : some c = some b := head
      refine congrArg₂ List.cons (Option.some.inj hc).symm (ih ys ?_)
      intro i hi d
      simpa only [List.getElem?_cons_succ] using h (i + 1) (Nat.succ_le_succ hi) d

theorem isolate (x y : Word) (k : ℕ) (bound : 16 * (x.length + 2) ≤ k)
    (eq : signature k x = signature k y) : x = y := by
  apply word_ext
  intro i hi b
  obtain ⟨c, hd, hs, hp, hc⟩ := lookup i b
  have mem : c ∈ inventory k :=
    mem_inventory.mpr ⟨⟨by omega, by omega⟩, hp, by omega⟩
  obtain ⟨pick, h⟩ := signature_component mem
  exact hc x y ((h x).symm.trans ((congrArg pick eq).trans (h y)))

end IndexProbe
