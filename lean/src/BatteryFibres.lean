import BatteryState

/-! Exact fibres of all past measurements and a fixed threshold.
Unlike a bound on the error of a particular fitting method, this
calculation is independent of the choice of any predictor. -/
namespace Elevator.Battery
open scoped Classical
noncomputable section

theorem visible {a b : Seed} {t i : ℕ} (eq : log a t=log b t) (lt : i<t) :
    fired a i=fired b i := by
  have p : level a i=level b i := congrFun eq ⟨i,lt⟩
  have s : live a i ↔ live b i := by unfold live;rw [p]
  rw [alive,alive] at s
  cases l : fired a i <;> cases r : fired b i <;> simp_all

theorem prior {a t : ℕ} : log (some a) t=log none t ↔ t≤a := by
  constructor
  · intro eq
    by_contra! lt
    have q := visible eq lt
    simp [fired] at q
  · intro h
    exact remembers h (first_appearance a).1.symm

theorem fixed_event {a t : ℕ} (lt : a<t) {b : Seed}
    (eq : log (some a) t=log b t) : b=some a := by
  have after := visible eq lt
  cases b with
  | none => simp [fired] at after
  | some m =>
    have le : m≤a := by simpa [fired] using after
    have before := visible eq (le.trans_lt lt)
    have ge : a≤m := by simpa [fired] using before
    rw [le_antisymm le ge]

theorem fibre (a b : Seed) (t : ℕ) :
    log a t=log b t ↔ a=b ∨ (log a t=log none t ∧ log b t=log none t) := by
  constructor
  · intro e
    by_cases h : log a t=log none t
    · exact .inr ⟨h,e.symm.trans h⟩
    · left
      cases a with
      | none => exact (h rfl).elim
      | some a => exact (fixed_event (lt_of_not_ge (mt prior.mpr h)) e).symm
  · rintro (rfl|⟨p,q⟩)
    · rfl
    · exact p.trans q.symm

theorem possible {a : Seed} {t : ℕ} (e : log a t=log none t) :
    level a t=edge+gap t ∨ level a t=edge-gap t := by
  cases a with
  | none => exact Or.inl (stable t)
  | some m =>
    rcases (prior.mp e).eq_or_lt with rfl|lt
    · exact Or.inr (at_event _)
    · left
      simp [level,damage,Nat.not_le.mpr lt]

theorem alternatives (t : ℕ) (x : ℚ) :
    (∃ a, log a t=log none t ∧ level a t=x) ↔
      x=edge+gap t ∨ x=edge-gap t := by
  constructor
  · rintro ⟨a,e,rfl⟩;exact possible e
  · rintro (rfl|rfl)
    · exact ⟨none,rfl,stable _⟩
    · exact ⟨some t,(first_appearance t).1.symm,at_event _⟩

theorem precision (t : ℕ) (x : ℚ) :
    (∀ a, log a t=log none t → |level a t-x|≤gap t) ↔ x=edge := by
  constructor
  · intro h
    have p := (abs_le.mp (h none rfl)).2
    have q := (abs_le.mp (h (some t) (first_appearance t).1.symm)).1
    rw [stable] at p
    rw [at_event] at q
    linarith
  · rintro rfl a e
    rcases possible e with p|p <;> rw [p] <;> apply abs_le.mpr <;>
      constructor <;> linarith [positive t]

theorem straddles (t : ℕ) (c : ℚ) :
    (∃ a b, log a t=log b t ∧ level a t≤c ∧ c<level b t) ↔
      edge-gap t≤c ∧ c<edge+gap t := by
  constructor
  · rintro ⟨a,b,e,l,r⟩
    rcases (fibre a b t).mp e with rfl|⟨p,q⟩
    · exact (not_lt.mpr l r).elim
    · rcases possible p with x|x <;> rcases possible q with y|y <;>
        constructor <;> linarith [positive t]
  · rintro ⟨l,r⟩
    exact ⟨some t,none,(first_appearance t).1.symm,(at_event t).trans_le l,r.trans_eq (stable t).symm⟩

theorem fine {ε : ℚ} (pos : 0<ε) :
    ∃ n, ∀ t≥n, 2*gap t<ε := by
  obtain ⟨n,e⟩ := exists_pow_lt_of_lt_one pos (show (1:ℚ)/2<1 by norm_num)
  refine ⟨n,fun t le => ?_⟩
  have a : 2*gap n<ε := by unfold gap;linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (falls.antitone le) (by norm_num)) a

theorem only_edge (c : ℚ) :
    (∀ t, ∃ a b, log a t=log b t ∧ level a t≤c ∧ c<level b t) ↔ c=edge := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨n,p⟩ := fine (abs_pos.mpr (sub_ne_zero.mpr ne))
    have g := p n le_rfl
    have z := (straddles n c).mp (h n)
    have a : |c-edge|≤gap n := abs_le.mpr (by constructor <;> linarith)
    linarith [positive n]
  · rintro rfl t
    exact (straddles _ _).mpr (by constructor <;> linarith [positive t])

theorem no_permanent_pair {a b : Seed} (e : ∀ t, log a t=log b t) : a=b := by
  cases a with
  | some n => exact (fixed_event (Nat.lt_succ_self n) (e (n+1))).symm
  | none =>
    cases b with
    | none => rfl
    | some m => exact ((first_appearance m).2 (e _)).elim

end
end Elevator.Battery
#print axioms Elevator.Battery.alternatives
#print axioms Elevator.Battery.only_edge
#print axioms Elevator.Battery.no_permanent_pair
