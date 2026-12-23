import OnePoint

/-! # An exact quantifier exchange for re-pairable positive and negative sides

The labels must define two fixed families. To exclude a full level it suffices
to defeat each Boolean decoder separately on some pair. The pair may depend
on the decoder. The conclusion gives one pair for all decoders at that level,
then one common point in the topological completion for the entire tower.
-/
namespace Exchange
open LivePairs OnePoint PNP

abbrev Table := List ℕ → Bool

def Fools (k : ℕ) (d : Table) (x y : Query) := d (view k x) = d (view k y)

theorem swap (P N : Set Query) (k : ℕ) :
    (∀ d : Table, ∃ x ∈ P, ∃ y ∈ N, Fools k d x y) ↔
      ∃ x ∈ P, ∃ y ∈ N, ∀ d : Table, Fools k d x y := by
  constructor
  · intro h
    classical
    -- One decoder asks whether the signature has ANY positive representative.
    let d : Table := fun a => decide (a ∈ view k '' P)
    obtain ⟨x,hx,y,hy,eq⟩ := h d
    have hit : d (view k x) = true := decide_eq_true (show view k x ∈ view k '' P from ⟨x,hx,rfl⟩)
    have mem : view k y ∈ view k '' P := of_decide_eq_true ((Eq.symm eq).trans hit)
    obtain ⟨z,hz,e⟩ := mem
    exact ⟨z,hz,y,hy,fun t => congrArg t e⟩
  · rintro ⟨x,hx,y,hy,all⟩ d
    exact ⟨x,hx,y,hy,all d⟩

/-- The same conclusion phrased as a collision of the entire joint signature. -/
theorem flatten (P N : Set Query) (k : ℕ) :
    (∀ d : Table, ∃ x ∈ P, ∃ y ∈ N, Fools k d x y) ↔
      ∃ x ∈ P, ∃ y ∈ N, view k x = view k y := by
  rw [swap]
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    refine ⟨x,hx,y,hy,?_⟩
    have e := h (fun v => decide (v = view k y))
    exact of_decide_eq_true (Eq.trans e (decide_eq_true (Eq.refl (view k y))))
  · rintro ⟨x,hx,y,hy,e⟩
    exact ⟨x,hx,y,hy,fun d => congrArg d e⟩

/-- The surviving positive endpoint need not be the one that fooled d. -/
theorem to_single_point (P N : Set Query) :
    (∀ k, ∀ d : Table, ∃ x ∈ P, ∃ y ∈ N, Fools k d x y) ↔
      ∃ z, z ∈ side P ∧ z ∈ side N := by
  rw [same_limit]
  exact forall_congr' (flatten P N)

def Separates (P N : Set Query) (k : ℕ) (d : Table) :=
  (∀ x ∈ P, d (view k x) = true) ∧ ∀ y ∈ N, d (view k y) = false

/-- A single finite Boolean repair, or a single exceptional point. -/
theorem dichotomy (P N : Set Query) :
    (∃ z, z ∈ side P ∧ z ∈ side N) ↔ ¬ ∃ k d, Separates P N k d := by
  rw [same_limit]
  constructor
  · rintro h ⟨k,d,hp,hn⟩
    obtain ⟨x,hx,y,hy,e⟩ := h k
    exact Bool.false_ne_true (((hn y hy).symm.trans (congrArg d e.symm)).trans (hp x hx))
  · intro no k
    classical
    by_contra h
    refine no ⟨k,fun a => decide (a ∈ view k '' P),?_,?_⟩
    · exact fun x hx => decide_eq_true (show view k x ∈ view k '' P from ⟨x,hx,rfl⟩)
    · intro y hy
      have dead : view k y ∉ view k '' P := by
        rintro ⟨x,hx,e⟩
        exact h ⟨x,hx,y,hy,e⟩
      exact decide_eq_false dead

/-- A uniform polynomial-time marker on the public pair already prevents
these particular families from meeting. This applies to infinite families too. -/
theorem marker {P N : Set Query} (T : Complexity.P)
    (hp : ∀ x ∈ P, Complexity.pair x.1 x.2 ∈ T.val)
    (hn : ∀ y ∈ N, Complexity.pair y.1 y.2 ∉ T.val) :
    ¬ ∃ z, z ∈ side P ∧ z ∈ side N := by
  classical
  obtain ⟨k,d,ok⟩ := ClockBridge.captured_of_mem_P_of_sweep ClockBridge.markedSweep T.property
  intro contact
  apply (dichotomy P N).mp contact
  refine ⟨k,d,fun x h => ?_,fun y h => ?_⟩
  · exact (ok _).trans (decide_eq_true (hp _ h))
  · exact (ok _).trans (decide_eq_false (hn _ h))

/-- For an arbitrary list of prescribed pairs the decoder-dependent condition
would be too weak: every two-coloring of a triangle has a monochromatic edge.
The two endpoint colors can be different on any given edge. -/
theorem not_for_arbitrary_pairs :
    (∀ d : Fin 3 → Bool, ∃ x y : Fin 3, x ≠ y ∧ d x = d y) ∧
    ¬ (∃ x y : Fin 3, x ≠ y ∧ ∀ d : Fin 3 → Bool, d x = d y) := by
  constructor
  · intro d
    have either : ∀ a b c : Bool, a=b ∨ a=c ∨ b=c := by decide
    rcases either (d 0) (d 1) (d 2) with a|b|c
    · exact ⟨0,1,by decide,a⟩
    · exact ⟨0,2,by decide,b⟩
    · exact ⟨1,2,by decide,c⟩
  · rintro ⟨x,y,ne,h⟩
    have eq := h (fun i => decide (i=y))
    simp [ne] at eq
end Exchange
