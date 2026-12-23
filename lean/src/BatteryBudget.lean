import BatteryStop

/-! Finite variant with a bound on the pre-existing event time.
Determine the exact number of completed cycles needed, both for
the moving question and for the fixed question of eventual failure. -/
namespace Elevator.Battery
open scoped Classical
noncomputable section

def within (m : ℕ) : Seed → Prop
  | none => True
  | some j => j≤m
def forever : Question := fun a _ => a=none

theorem beyond (m : ℕ) {a : Seed} (ok : within m a) (t : ℕ) (le : m≤t) :
    live a t ↔ a=none := by
  rw [alive]
  cases a with
  | none => exact iff_of_true rfl rfl
  | some u =>
    have bound : u≤t := (show u≤m from ok).trans le
    simp [fired,bound]

theorem by_time (q : Question) (m : ℕ)
    (left : ∀ t, q none t)
    (right : ∀ t, ¬q (some t) t)
    (final : ∀ a, within m a → (q a (m+1) ↔ live a m)) (d : ℕ) :
    By (within m) q d ↔ m<d := by
  constructor
  · rintro ⟨p,h⟩
    by_contra! late
    obtain ⟨t,le,b,done,eq⟩ := h none trivial
    have twin := replay done (first_appearance t).1
    obtain ⟨r,_,c,also,pair⟩ := h (some t) (le.trans late)
    obtain ⟨rfl,rfl⟩ := unique twin also
    exact right t (pair.mp (eq.mpr (left t)))
  · intro lt
    let p : Policy := fun t z => if e : t=m+1 then some (okBefore m (e ▸ z)) else none
    refine ⟨p,fun a ok => ⟨m+1,lt,_,⟨?_,?_⟩,(read_back m a).trans (final a ok).symm⟩⟩
    · simp only [p,dite_true]
    · exact fun i l => dite_eq_right (ne_of_lt l)

theorem exact_budget (m d : ℕ) :
    (By (within m) live d ↔ m<d) ∧ (By (within m) forever d ↔ m<d) := by
  have lift (a : Seed) (h : within m a) : live a (m+1) ↔ live a m :=
    (beyond m h _ (Nat.le_succ _)).trans (beyond m h _ le_rfl).symm
  exact ⟨by_time live m (fun t => (opposite t).1) (fun t => (opposite t).2) lift d,
    by_time forever m (fun _ => rfl) (fun _ h => by cases h)
      (fun _ h => (beyond m h _ le_rfl).symm) d⟩

theorem dyadic (n d : ℕ) :
    By (within (2^n-1)) forever d ↔ 2^n≤d := by
  rw [(exact_budget _ _).2]
  have t := Nat.two_pow_pos n
  omega

/-- For the fixed predicate only the no-event seed is positive.
With no false positive and a deadline at most m, exactly that
one seed must be rejected. -/
theorem one_hole {m : ℕ} {p : Policy}
    (total : ∀ a, within m a → ∃ t≤m, ∃ b, Stop p a t b)
    (sound : ∀ a, within m a → ∀ t, Stop p a t true → forever a t) :
    ∀ a, within m a → ((∃ t, Stop p a t false ∧ forever a t) ↔ a=none) := by
  intro a ok
  constructor
  · rintro ⟨_,_,x⟩;exact x
  · rintro rfl
    obtain ⟨t,le,b,stop⟩ := total none ok
    cases b with
    | false => exact ⟨t,stop,rfl⟩
    | true =>
      have e : some t=none := sound (some t) le t (replay stop (first_appearance t).1)
      cases e

theorem no_forever (p : Policy) : ¬Solves p forever := by
  intro h
  obtain ⟨t,b,done,eq⟩ := h none
  have e : some t=none := (consistent _ h (replay done (first_appearance t).1)).mp (eq.mpr rfl)
  cases e

end
end Elevator.Battery
#print axioms Elevator.Battery.exact_budget
#print axioms Elevator.Battery.dyadic
#print axioms Elevator.Battery.one_hole
#print axioms Elevator.Battery.no_forever
