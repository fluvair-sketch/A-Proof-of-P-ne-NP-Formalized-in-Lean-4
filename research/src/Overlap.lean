import LevelLaw

/-! # Relaxing global selection: the two-report intersection criterion

Each allowed candidate is required to preserve the forced direction. The
choice made after a Boolean challenge may vary with the challenge. This is
not a claim that there is a single common new name for the whole old cell.
-/
namespace Overlap
open DescentLaw LivePairs LiveFork PNP
open scoped Classical
variable {X Y Z : Type}

def Meets (S : Set X) (old : X → Y) (R : X → Set Z) :=
  ∀ x ∈ S, ∀ y ∈ S, old x = old y → ∃ a, a ∈ R x ∧ a ∈ R y

def Boolean (S : Set X) (old : X → Y) (R : X → Set Z) :=
  ∀ h : Z → Bool, ∃ d : Y → Bool, ∀ x ∈ S, ∃ a ∈ R x, h a = d (old x)

theorem exchange (S : Set X) (old : X → Y) (R : X → Set Z) :
    Meets S old R ↔ Boolean S old R := by
  constructor
  · intro m h
    let must (v : Y) := ∃ x ∈ S, old x = v ∧ ∀ a ∈ R x, h a = true
    refine ⟨fun v => decide (must v),?_⟩
    intro x hx
    by_cases p : must (old x)
    · obtain ⟨y,hy,e,all⟩ := p
      obtain ⟨a,u,v⟩ := m x hx y hy e.symm
      exact ⟨a,u,(all a v).trans (decide_eq_true ⟨y,hy,e,all⟩).symm⟩
    · have existsF : ∃ a ∈ R x, h a = false := by
        by_contra bad
        apply p
        exact ⟨x,hx,rfl,fun a ha => Bool.eq_true_of_not_eq_false (fun e => bad ⟨a,ha,e⟩)⟩
      obtain ⟨a,ha,e⟩ := existsF
      exact ⟨a,ha,e.trans (decide_eq_false p).symm⟩
  · intro pass x hx y hy e
    obtain ⟨d,same⟩ := pass (fun a => decide (a ∈ R x))
    obtain ⟨a,u,h1⟩ := same x hx
    obtain ⟨b,v,h2⟩ := same y hy
    have hb := h2.trans ((congrArg d e.symm).trans (h1.symm.trans (decide_eq_true u)))
    exact ⟨b,of_decide_eq_true hb,v⟩

/-- Pairwise overlap is strictly weaker than a common report selector. -/
theorem triangle :
    Boolean (Set.univ : Set (Fin 3)) (fun _ => ()) (fun x => {a : Fin 3 | a ≠ x}) ∧
    ¬ ∃ d : Unit → Fin 3, ∀ x : Fin 3, d () ≠ x := by
  constructor
  · apply (exchange _ _ _).mp
    intro x _ y _ _
    exact (by decide : ∀ x y : Fin 3, ∃ z : Fin 3, z ≠ x ∧ z ≠ y) x y
  · rintro ⟨d,h⟩
    exact h _ rfl

def names (A : Query → Set Query) (fresh : Query → Z) (q : Query) := fresh '' A q

structure Turn (S T : Set Query) (old : Query → Y) (fresh : Query → Z)
    (A : Query → Set Query) : Prop where
  legal : ∀ x ∈ S, A x ⊆ T
  safe : ∀ x ∈ S, ∀ y ∈ A x, ∀ b, Forced x b → Forced y b
  coupled : Boolean S old (names A fresh)

theorem Turn.carry {S T : Set Query} {old : Query → Y} {fresh : Query → Z}
    {A : Query → Set Query} (t : Turn S T old fresh A) (mix : Clash S old) : Clash T fresh := by
  obtain ⟨x,hx,y,hy,l,r,e⟩ := mix
  obtain ⟨_,⟨u,hu,eu⟩,v,hv,ev⟩ := (exchange _ _ _).mpr t.coupled x hx y hy e
  exact ⟨u,t.legal _ hx hu,v,t.legal _ hy hv,t.safe _ hx _ hu _ l,
    t.safe _ hy _ hv _ r,eu.trans ev.symm⟩

theorem propagate (D : ℕ → Set Query) (A : ℕ → Query → Set Query) (start : ℕ)
    (root : Clash (D 0) (view start))
    (move : ∀ i, Turn (D i) (D (i+1)) (view (start+i)) (view (start+(i+1))) (A i)) :
    ArithmeticTransfer.SourceTransfer := by
  have every (i : ℕ) : Clash (D i) (view (start+i)) := by
    induction i with
    | zero => exact root
    | succ i ih => exact (move i).carry ih
  apply one_switch.mpr
  apply (OnePoint.same_limit _ _).mpr
  intro i
  obtain ⟨x,_,y,_,a,b,e⟩ := every i
  exact ⟨x,a,y,b,lower (Nat.le_add_left _ _) e⟩
end Overlap
