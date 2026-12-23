import BatteryFibres

/-! Policies get the entire exact past, a clock, unlimited internal
calculation and permission to stop whenever they wish. No finite
common stopping bound is assumed for the unbounded experiment. -/
namespace Elevator.Battery
open scoped Classical
noncomputable section

abbrev Policy := (t : ℕ) → Log t → Option Bool
abbrev Question := Seed → ℕ → Prop

def Stop (p : Policy) (a : Seed) (t : ℕ) (b : Bool) :=
  p t (log a t)=some b ∧ ∀ i<t, p i (log a i)=none
def Solves (p : Policy) (q : Question) :=
  ∀ a, ∃ t b, Stop p a t b ∧ (b=true ↔ q a t)
def By (seeds : Seed → Prop) (q : Question) (d : ℕ) :=
  ∃ p : Policy, ∀ a, seeds a → ∃ t≤d, ∃ b, Stop p a t b ∧ (b=true ↔ q a t)
def Sound (p : Policy) (q : Question) :=
  ∀ a t, Stop p a t true → q a t

variable {p : Policy} {t r : ℕ} {a b : Seed} {x y : Bool}

theorem replay (h : Stop p a t x) (e : log a t=log b t) : Stop p b t x := by
  refine ⟨by rw [←e];exact h.1, fun i lt => ?_⟩
  rw [←remembers lt.le e]
  exact h.2 i lt

theorem unique (h : Stop p a t x) (g : Stop p a r y) : t=r ∧ x=y := by
  have u : t=r := by
    rcases lt_trichotomy t r with l|l|l
    · cases h.1.symm.trans (g.2 t l)
    · exact l
    · cases g.1.symm.trans (h.2 r l)
  subst r
  exact ⟨rfl,Option.some.inj (h.1.symm.trans g.1)⟩

theorem obstruction (q : Question) (e : log a t=log b t)
    (left : q a t) (right : ¬q b t) (done : Stop p a t x) :
    ∃ z, Stop p z t x ∧ ¬(x=true ↔ q z t) := by
  cases x with
  | false => exact ⟨a,done,fun h => Bool.false_ne_true (h.mpr left)⟩
  | true => exact ⟨b,replay done e,fun h => right (h.mp rfl)⟩

theorem consistent (q : Question) (good : Solves p q) (done : Stop p a t x) :
    x=true ↔ q a t := by
  obtain ⟨u,v,past,eq⟩ := good a
  obtain ⟨rfl,rfl⟩ := unique done past
  exact eq

/-- All error-free programs have to wait forever on the same healthy
seed if "error-free" is understood as requiring both truth values. -/
theorem no_now (p : Policy) : ¬Solves p live := by
  intro h
  obtain ⟨t,b,stop,_⟩ := h none
  obtain ⟨a,done,bad⟩ := obstruction live (first_appearance t).1
    (opposite t).1 (opposite t).2 stop
  exact bad (consistent live h done)

theorem forced_miss (safe : Sound p live) (done : Stop p none t x) :
    x=false ∧ live none t := by
  refine ⟨?_,(opposite t).1⟩
  cases x with
  | false => rfl
  | true => exact ((opposite t).2 (safe _ _ (replay done (first_appearance t).1))).elim

def knownAt (q : Question) (k : ℕ) := ∃ read : Log k → Bool,
  ∀ a, read (log a k)=true ↔ q a k

theorem fixed_after (f : Seed → Prop) {s u : ℕ} (le : s≤u)
    (knows : knownAt (fun a _ => f a) s) :
    knownAt (fun a _ => f a) u := by
  obtain ⟨read,h⟩ := knows
  exact ⟨fun z => read (fun i => z ⟨i.val,i.isLt.trans_le le⟩),fun a => h a⟩

def past (h : ℕ) : Question := fun a _ => live a h
def okBefore (h : ℕ) : Log (h+1) → Bool := fun z => decide (edge<z (Fin.last h))

theorem read_back (h : ℕ) (a : Seed) : okBefore h (log a (h+1))=true ↔ live a h := by
  simp only [okBefore,read_old,live]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem stopped_at_iff (q : Question) (t : ℕ) :
    knownAt q t ↔ ∀ a b, log a t=log b t → (q a t ↔ q b t) := by
  constructor
  · rintro ⟨read,h⟩ a b e;rw [←h,←h,e]
  · intro eq
    refine ⟨fun v => decide (∃ a, log a t=v ∧ q a t),fun a => ?_⟩
    rw [decide_eq_true_eq]
    exact ⟨fun ⟨b,e,z⟩ => (eq b a e).mp z,fun z => ⟨_,rfl,z⟩⟩

theorem fixed_deadline (h d : ℕ) : By (fun _ => True) (past h) d ↔ h<d := by
  constructor
  · rintro ⟨p,ok⟩
    by_contra! late
    obtain ⟨t,le,b,stop,truth⟩ := ok none trivial
    have twin := replay stop (remembers (le.trans late) (first_appearance h).1)
    obtain ⟨r,_,c,also,pair⟩ := ok (some h) trivial
    obtain ⟨rfl,rfl⟩ := unique twin also
    exact (opposite h).2 (pair.mp (truth.mpr (opposite h).1))
  · intro lt
    let p : Policy := fun t z => if e : t=h+1 then some (okBefore h (e ▸ z)) else none
    refine ⟨p,fun a _ => ⟨h+1,lt,_,⟨?_,?_⟩,read_back h a⟩⟩
    · simp only [p,dite_true]
    · intro i l
      exact dite_eq_right (ne_of_lt l)

theorem contrast (t : ℕ) :
    ¬knownAt live t ∧ knownAt (past t) (t+1) ∧ ¬knownAt live (t+1) := by
  have no (u) : ¬knownAt live u := by
    intro h
    exact (opposite u).2 (((stopped_at_iff live _).mp h _ _ (first_appearance u).1).mp (opposite u).1)
  exact ⟨no _,⟨okBefore t,read_back t⟩,no _⟩

end
end Elevator.Battery
#print axioms Elevator.Battery.no_now
#print axioms Elevator.Battery.forced_miss
#print axioms Elevator.Battery.fixed_deadline
#print axioms Elevator.Battery.contrast
