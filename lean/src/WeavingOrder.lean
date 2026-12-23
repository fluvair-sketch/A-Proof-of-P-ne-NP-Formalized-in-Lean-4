import Std

/-! Elementary statements used for the analogies in sections 1, 5, 6 and 10.
The gate lemma concerns a specified output. It does not confer a free
transformation on an arbitrary circuit. -/
namespace WeavingPaper

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

def factors (obs : X → Y) (test : X → Prop) :=
  ∃ g : Y → Prop, ∀ x, g (obs x) ↔ test x

theorem factors_iff (obs : X → Y) (test : X → Prop) :
    factors obs test ↔ ∀ x y, obs x = obs y → (test x ↔ test y) := by
  constructor
  · rintro ⟨g,h⟩ x y e
    rw [← h x, ← h y, e]
  intro stable
  refine ⟨fun a => ∃ x, obs x=a ∧ test x, fun x => ⟨?_,fun p => ⟨x,rfl,p⟩⟩⟩
  rintro ⟨y,e,p⟩
  exact (stable y x e).mp p

theorem lost_persists {obs : X → Y} {test : X → Prop}
    (loss : ¬ factors obs test) (post : Y → Z) :
    ¬ factors (fun x => post (obs x)) test := by
  rintro ⟨g,h⟩
  exact loss ⟨fun a => g (post a),h⟩

/-- No repeat before a *first* halt, assuming the complete configuration
    evolves deterministically. Repeated control states are allowed. -/
theorem no_repeat (f : X → X) (c : Nat → X) (step : ∀ t, c (t+1)=f (c t))
    (halt : X → Prop) {T : Nat} (done : halt (c T))
    (first : ∀ t, t < T → ¬ halt (c t)) {i j : Nat}
    (ij : i < j) (stop : j ≤ T) : c i ≠ c j := by
  intro eq
  have matchAt (n : Nat) : c (i+n)=c (j+n) := by
    induction n with
    | zero => exact eq
    | succ n ih => rw [←Nat.add_assoc,←Nat.add_assoc,step,step,ih]
  have early := matchAt (T-j)
  rw [Nat.add_sub_of_le stop] at early
  exact first _ (by show i+(T-j)<T; omega) (early.symm ▸ done)

/-- Replacing a named gate by an equal value on the restricted domain
    preserves every fixed downstream use of the gate, including fan-out. -/
theorem eliminate (domain : X → Prop) (gate replacement : X → Y)
    (rest : X → Y → Z) (agree : ∀ x, domain x → gate x=replacement x)
    (x : X) (ok : domain x) :
    rest x (gate x) = rest x (replacement x) := by rw [agree x ok]

theorem same_interval {a t b : Nat} (start : a ≤ t) (finish : t ≤ b) :
    (t-a)+(b-t)=b-a ∧ (b-a)-(b-t)=t-a := by omega

end WeavingPaper
