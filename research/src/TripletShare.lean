import TripletCover

/-! The input-variable coordinates are shared across panels.
Every other coordinate is private to its panel. The second panel
does not read any shared input variables in its individual test. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}

abbrev Slot := ℕ ⊕ (Bool × Place × Fin 5)
abbrev Data := Slot → Bool
def attach (b : Bool) : Cell → Slot
  | .inl (.inl (.inl j)) => .inl j
  | .inl (.inl (.inr i)) => .inr (b,i,0)
  | .inl (.inr (i,false)) => .inr (b,i,1)
  | .inl (.inr (i,true)) => .inr (b,i,2)
  | .inr (i,false) => .inr (b,i,3)
  | .inr (i,true) => .inr (b,i,4)
def localAt (i : Place) (j : Fin 5) : Cell :=
  if j=0 then .inl (.inl (.inr i))
  else if j=1 then .inl (.inr (i,false))
  else if j=2 then .inl (.inr (i,true))
  else if j=3 then .inr (i,false)
  else .inr (i,true)
def embed (d : Bool) : Slot → Bool × Cell
  | .inl j => (d,.inl (.inl (.inl j)))
  | .inr (b,i,j) => (b,localAt i j)
theorem injective (d : Bool) : Function.Injective (embed d) := by
  have h : Function.LeftInverse (fun p : Bool × Cell => attach p.1 p.2) (embed d) := by
    rintro (i|⟨b,i,j⟩)
    · rfl
    fin_cases j <;> rfl
  exact h.injective

theorem back (q : Cell) (h : d=b ∨ ¬ignored q) : embed d (attach b q)=(b,q) := by
  rcases q with (((j|i)|⟨i,v⟩)|⟨i,v⟩)
  · obtain rfl := h.resolve_right (by simp [ignored])
    rfl
  · rfl
  · cases v <;> rfl
  cases v <;> rfl

def branch (d : Bool) (f : ℕ → Block) (n : ℕ) (s : Data) :=
  ∀ b, installed (Tandem.mode d b) f n (s ∘ attach b)
def separate (d : Bool) (f : ℕ → Block) (n : ℕ) (v : Bool × Cell → Bool) :=
  ∀ b, installed (Tandem.mode d b) f n (fun p => v (b,p))

theorem independent (d : Bool) (f : ℕ → Block) (n : ℕ) : Covers (separate d f n) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ x y eqxy
  have ok (b) := covers (Tandem.mode d b) f n
  by_cases e : b=c
  · subst c
    obtain ⟨a,g,k,l⟩ := ok b i j x y (fun eq => eqxy (congrArg (Prod.mk b) eq))
    have aux (c) : ∃ v, installed (Tandem.mode d c) f n v :=
      (Tandem.one (ok c) i x).imp (fun _ => And.left)
    choose v h using aux
    refine ⟨fun p => if p.1=b then a p.2 else v p.1 p.2,fun q => ?_,by simpa using k,by simpa using l⟩
    by_cases q₀ : q=b
    · subst q;simpa using g
    simpa [q₀] using h q
  obtain ⟨a,p,k⟩ := Tandem.one (ok b) i x
  obtain ⟨v,q,l⟩ := Tandem.one (ok c) j y
  refine ⟨fun t => if t.1=b then a t.2 else v t.2,fun t => ?_,
    by simpa using k,by simpa [Ne.symm e] using l⟩
  by_cases h : t=b
  · subst t;simpa using p
  have w : t=c := by cases b <;> cases c <;> cases t <;> first | rfl | contradiction
  subst t;simpa [Ne.symm e] using q

theorem unrestricted (d : Bool) (f : ℕ → Block) (n : ℕ) : Covers (branch d f n) := by
  intro i j a b h
  obtain ⟨v,g,p,q⟩ := independent d f n (embed d i) (embed d j) a b
    (fun x => h (injective d x))
  refine ⟨v ∘ embed d,fun r => ?_,p,q⟩
  have u := g r
  by_cases e : d=r
  · have k : (v ∘ embed d) ∘ attach r=fun p => v (r,p) :=
      funext (fun p => congrArg v (back p (.inl e)))
    rw [k]
    exact u
  have t : Tandem.mode d r=false := decide_eq_false e
  rw [t] at u ⊢
  exact invisible u (fun p y => congrArg v (back p (.inr y)))

end
end KnotRoundTrip.Next.Shore.Triplet
