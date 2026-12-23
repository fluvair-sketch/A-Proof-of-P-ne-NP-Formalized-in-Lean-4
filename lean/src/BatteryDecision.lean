import BatteryStop
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-! Exact quantifiers for adaptive stopping with full memory. No
computability requirement on rules. The sufficiency proof chooses
the first time at which every compatible state has the same answer. -/
namespace Elevator.Decision
open scoped Classical
noncomputable section

variable {X : Type} {O : ℕ → Type}

def Recall (h : X → (t : ℕ) → O t) :=
  ∀ {a b t s}, s≤t → h a t=h b t → h a s=h b s

variable (h : X → (t : ℕ) → O t) (q : X → ℕ → Prop)
abbrev Rule (O : ℕ → Type) := (t : ℕ) → O t → Option Bool
def stops (p : Rule O) (a : X) (t : ℕ) (b : Bool) :=
  p t (h a t)=some b ∧ ∀ i<t, p i (h a i)=none

def solved := ∃ p : Rule O, ∀ a, ∃ t b, stops h p a t b ∧ (b=true ↔ q a t)
def clear (t : ℕ) (z : O t) :=
  ∀ a b, h a t=z → h b t=z → (q a t ↔ q b t)
def vote (t : ℕ) (z : O t) := decide (∃ a, h a t=z ∧ q a t)
def firstClear : Rule O := fun t z => if clear h q t z then some (vote h q t z) else none

def contested (a : X) (t : ℕ) := ∃ b, h a t=h b t ∧ ¬(q a t ↔ q b t)

theorem unique {p : Rule O} {a : X} {t r : ℕ} {x y : Bool}
    (u : stops h p a t x) (v : stops h p a r y) : t=r ∧ x=y := by
  rcases lt_trichotomy t r with lt|eq|lt
  · cases u.1.symm.trans (v.2 _ lt)
  · subst r;exact ⟨rfl,Option.some.inj (u.1.symm.trans v.1)⟩
  · cases v.1.symm.trans (u.2 _ lt)

theorem safe_at (a : X) (t : ℕ) : clear h q t (h a t) ↔ ¬contested h q a t := by
  constructor
  · rintro ok ⟨b,p,e⟩;exact e (ok a b rfl p.symm)
  · intro no u v p r
    have agree (b : X) (eq : h b t=h a t) : q a t ↔ q b t :=
      Classical.byContradiction fun s => no ⟨b,eq.symm,s⟩
    exact (agree u p).symm.trans (agree v r)

theorem strategy (memory : Recall h) :
    solved h q ↔ ∀ a, ∃ t, ¬contested h q a t := by
  constructor
  · rintro ⟨p,ok⟩ a
    obtain ⟨t,x,ended,eq⟩ := ok a
    refine ⟨t,?_⟩
    rintro ⟨b,twin,diff⟩
    have dup : stops h p b t x :=
      ⟨by rw [←twin];exact ended.1,fun i lt => by rw [←memory lt.le twin];exact ended.2 i lt⟩
    obtain ⟨r,y,w,ans⟩ := ok b
    obtain ⟨rfl,rfl⟩ := unique h dup w
    exact diff (eq.symm.trans ans)
  · intro eventually
    refine ⟨firstClear h q,fun a => ?_⟩
    obtain ⟨s,c⟩ := eventually a
    have seen : ∃ t, clear h q t (h a t) := ⟨s,(safe_at _ _ _ _).mpr c⟩
    let t := Nat.find seen
    have late : clear h q t (h a t) := Nat.find_spec seen
    refine ⟨t,vote h q t (h a t),⟨ite_eq_left late,fun i lt => ite_eq_right (Nat.find_min seen lt)⟩,?_⟩
    rw [vote,decide_eq_true_eq]
    exact ⟨fun ⟨b,e,l⟩ => (late b a e rfl).mp l,fun p => ⟨a,rfl,p⟩⟩

theorem diagonal (memory : Recall h) :
    ¬solved h q ↔ ∃ a, ∀ t, ∃ b, h a t=h b t ∧ ¬(q a t ↔ q b t) := by
  rw [strategy h q memory]
  simp only [not_forall,not_exists,not_not,contested]

/-- On finitely many original inputs, a fixed-label obstruction
eventually has a permanent pair. No rate bound is claimed. -/
theorem finite [Fintype X] (memory : Recall h) (f : X → Prop) :
    ¬solved h (fun a _ => f a) ↔ ∃ a b, (∀ t, h a t=h b t) ∧ ¬(f a ↔ f b) := by
  rw [diagonal h (fun a _ => f a) memory]
  constructor
  · rintro ⟨a,g⟩
    by_contra bad
    have eventual (b : X) : ∃ s, h a s=h b s → (f a ↔ f b) := by
      by_cases same : f a ↔ f b
      · exact ⟨0,fun _ => same⟩
      · have ne : ¬∀ t, h a t=h b t := fun e => bad ⟨a,b,e,same⟩
        obtain ⟨t,k⟩ := not_forall.mp ne
        exact ⟨t,fun v => (k v).elim⟩
    choose s separates using eventual
    obtain ⟨b,e,d⟩ := g (Finset.univ.sup s)
    exact d (separates b (memory (Finset.le_sup (f:=s) (Finset.mem_univ b)) e))
  · rintro ⟨a,b,e,d⟩;exact ⟨a,fun t => ⟨b,e t,d⟩⟩

theorem public_input (q : X → Prop) :
    solved (O:=fun _ => X) (fun a _ => a) (fun a _ => q a) := by
  refine ⟨fun _ x => some (decide (q x)), fun a => ⟨0,_,⟨rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩,?_⟩⟩
  exact ⟨of_decide_eq_true,decide_eq_true⟩

end
end Elevator.Decision
#print axioms Elevator.Decision.diagonal
#print axioms Elevator.Decision.finite
#print axioms Elevator.Decision.public_input
