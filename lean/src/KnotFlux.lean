import PlainSeal

/-!
At each rail site one can toggle both ends of an edge over F₂.
Interior horizontal edges and the shared rung are exactly the degrees
of freedom of the old law. Boundary values are specified individually.
-/
namespace KnotRoundTrip.Flux
open TwistSeal FiberBalance

def plus (u v : Rails) : Rails := fun j => cross (u j) (v j)
def impulse (b : Bool) : Rails := slot 0 (fun s => s && b)
def clear : Rails := fun _ => empty

theorem row_plus (n : ℕ) (u v : Rails) (k : ℕ) :
    row n (plus u v) k = cross (row n u k) (row n v k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [row,ih,plus]
    funext a
    exact (by decide : ∀ b c d e : Bool,
      ((b ^^ c) ^^ (d ^^ e)) = ((b ^^ d) ^^ (c ^^ e))) _ _ _ _

theorem additive (n : ℕ) (u v : Rails) :
    bulk n (plus u v) = (bulk n u ^^ bulk n v) := by
  unfold bulk accumulated prefixAt
  rw [row_plus,flux_cross]

theorem impulse_bulk (n : ℕ) (b : Bool) : bulk n (impulse b)=b := by
  rw [bulk,impulse,at_slot (by omega) (by omega)]
  cases b <;> rfl

theorem zero_bulk (n : ℕ) : bulk n clear=false := by
  have z : clear=impulse false := by
    funext i a
    by_cases e : i=0 <;> simp [impulse,slot,clear,empty,e]
  rw [z,impulse_bulk]

theorem original (n : ℕ) : bulk n charge=true := by
  have e : charge=impulse true := by
    funext j s
    by_cases h : j=0 <;> simp [charge,impulse,slot,empty,h]
  rw [e,impulse_bulk]

def transport (n : ℕ) (d : Rails) (L R : Rail) :=
  ∃ (v : Rails) (r : ℤ → Bool),
    (∀ j : ℤ, -(n:ℤ) ≤ j → j ≤ n → ∀ s,
      ((v (j-1) s ^^ v j s) ^^ r j) = d j s) ∧
    v (-(n:ℤ)-1) = L ∧ v n = R

theorem exact_transport (n : ℕ) (d : Rails) (L R : Rail) :
    transport n d L R ↔ bulk n d = flux (cross R L) := by
  have link : PlainSeal.feasible n (plus d charge) (cross R L) ↔
      bulk n d = flux (cross R L) := by
    rw [PlainSeal.prescribe,additive,original]
    exact (by decide : ∀ u v : Bool, (u ^^ (v ^^ true))=true ↔ v=u) _ _
  rw [← link]
  constructor
  · rintro ⟨v,r,h,l,a⟩
    refine ⟨v,r,fun j lo hi s => ?_,?_⟩
    · unfold inside
      rw [h j lo hi s]
      rfl
    · funext s
      rw [PlainSeal.gap,l,a]
      rfl
  · rintro ⟨x,r,h,g⟩
    let t := -(n:ℤ)-1
    let v : Rails := fun j s => ((x j s ^^ x t s) ^^ L s)
    refine ⟨v,r,fun j lo hi s => ?_,?_,?_⟩
    · have m := h j lo hi s
      unfold inside plus cross at m
      exact (by decide : ∀ a b c l e f u : Bool,
        (((a ^^ b) ^^ e) ^^ f)=(u ^^ f) →
        ((((a ^^ c) ^^ l) ^^ ((b ^^ c) ^^ l)) ^^ e)=u)
        _ _ (x t s) (L s) _ _ _ m
    · funext s
      exact (by decide : ∀ a b : Bool, ((a ^^ a) ^^ b)=b) (x t s) (L s)
    · funext s
      exact (by decide : ∀ a b c e : Bool, (a ^^ b)=(c ^^ e) →
        ((a ^^ b) ^^ e)=c) _ _ _ _ (congrFun g s)

/-- Difference by a boundary with no change at either endpoint. -/
def deform (n : ℕ) (u v : Rails) := transport n (plus u v) empty empty

theorem classes (n : ℕ) (u v : Rails) :
    deform n u v ↔ bulk n u=bulk n v := by
  rw [deform,exact_transport,additive,show flux (cross empty empty)=false from rfl]
  exact (by decide : ∀ a b : Bool, (a ^^ b)=false ↔ a=b) _ _

/-- Universal property: even an arbitrary, nonlinear invariant of
these deformations factors uniquely through the one parity bit. -/
theorem complete {A : Type*} (n : ℕ) (I : Rails → A)
    (respect : ∀ u v, deform n u v → I u=I v) :
    ∃! J : Bool → A, ∀ d, I d=J (bulk n d) := by
  refine ⟨fun b => I (impulse b),fun d => respect _ _ ((classes _ _ _).mpr ?_),?_⟩
  · rw [impulse_bulk]
  · intro J h
    funext b
    have e := h (impulse b)
    rw [impulse_bulk] at e
    exact e.symm

theorem no_additive_turn (I : Rails → ℤ)
    (add : ∀ u v, I (plus u v)=I u + I v) (d : Rails) : I d=0 := by
  have diag (u : Rails) : plus u u=clear := by
    funext i s; exact Bool.xor_self _
  have x := add clear clear
  have y := add d d
  rw [diag] at x y
  omega

end KnotRoundTrip.Flux
