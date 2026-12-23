import DescentLaw

/-! # Iterating a local law at consecutive full levels -/
namespace LevelLaw
open PNP LivePairs LiveFork DescentLaw
open scoped Classical
noncomputable section

/-- A particular step need only be valid on its current family. No claim of
effectiveness or nonemptiness is contained in this definition. -/
structure Wheel where
  start : ℕ
  domain : ℕ → Set Query
  advance : ℕ → Query → Query
  into : ∀ i, Set.MapsTo (advance i) (domain i) (domain (i+1))
  turn : ∀ i, Law (domain i) (view (start+i)) (view (start+(i+1))) (advance i)
  seed : Clash (domain 0) (view start)

namespace Wheel
variable (M : Wheel)

def run (q : Query) : ℕ → Query
  | 0 => q
  | i+1 => M.advance i (run q i)

theorem mem {q : Query} (hq : q ∈ M.domain 0) (i : ℕ) : M.run q i ∈ M.domain i := by
  induction i with
  | zero => exact hq
  | succ i ih => exact M.into i ih

theorem iter (i : ℕ) :
    Law (M.domain 0) (view M.start) (view (M.start+i)) (fun q => M.run q i) := by
  induction i with
  | zero => exact ⟨fun _ _ _ _ e => e,fun _ _ _ h => h⟩
  | succ i ih => exact ih.comp (M.turn i) (fun _ hx => M.mem hx i)

theorem mixed (i : ℕ) : Clash (M.domain i) (view (M.start+i)) :=
  (M.iter i).carry (fun _ hx => M.mem hx i) M.seed

/-- Once the first pair is chosen the subsequent pair need never be
selected again, and neither continuation uses a choice of decoder. -/
theorem two : ∃ a b, ∀ i,
    Forced (M.run a i) false ∧ Forced (M.run b i) true ∧
    view (M.start+i) (M.run a i) = view (M.start+i) (M.run b i) := by
  obtain ⟨a,ha,b,hb,l,r,e⟩ := M.seed
  exact ⟨a,b,fun i => ⟨(M.iter i).keeps _ ha _ l,(M.iter i).keeps _ hb _ r,
    (M.iter i).fibers _ ha _ hb e⟩⟩

include M in
theorem source : ArithmeticTransfer.SourceTransfer := by
  apply one_switch.mpr
  apply (OnePoint.same_limit _ _).mpr
  intro k
  obtain ⟨x,_,y,_,l,r,e⟩ := M.mixed k
  exact ⟨x,l,y,r,lower (Nat.le_add_left k M.start) e⟩
end Wheel

/-- Pure existence admits a two-row lookup using preselected rows. This
converse is deliberately separated from constructive, blind re-encoding. -/
theorem weak_converse (r1 : ArithmeticTransfer.SourceTransfer) : Nonempty Wheel := by
  obtain ⟨z,hz⟩ := one_switch.mp r1
  have pairs (n : ℕ) : ∃ x y : Query, Forced x false ∧ Forced y true ∧ view n x = view n y := by
    obtain ⟨a,c,_,e,_⟩ := SameCenter.square hz n 0
    exact ⟨a.1,a.2,c.1,c.2.1,e⟩
  choose x y l r eq using pairs
  have neq (i : ℕ) : y i ≠ x i := by
    intro e
    have bad := r i
    rw [e] at bad
    exact Bool.false_ne_true ((bad.2 false).mp (((l i).2 false).mpr rfl))
  let S (i : ℕ) : Set Query := {q | q = x i ∨ q = y i}
  let E (i : ℕ) (q : Query) := if q = x i then x (i+1) else y (i+1)
  have old (i) (q) (hq : q ∈ S i) : view i q = view i (y i) := by
    rcases hq with h|h
    · rw [h,eq]
    · rw [h]
  have into (i) : Set.MapsTo (E i) (S i) (S (i+1)) := by
    intro q _
    unfold E
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨⟨0,S,E,into,?_,?_⟩⟩
  · intro i
    rw [Nat.zero_add,Nat.zero_add]
    constructor
    · intro a ha b hb _
      exact (old _ _ (into i ha)).trans (old _ _ (into i hb)).symm
    · intro a ha b f
      rcases ha with h|h
      · subst a
        have eb : b = false := ((l i).2 b).mp ((f.2 b).mpr rfl)
        rw [eb,show E i (x i) = x (i+1) by simp [E]]
        exact l _
      · subst a
        have eb : b = true := ((r i).2 b).mp ((f.2 b).mpr rfl)
        rw [eb,show E i (y i) = y (i+1) by simp [E,neq i]]
        exact r _
  · exact ⟨x 0,Or.inl rfl,y 0,Or.inr rfl,l 0,r 0,eq 0⟩

theorem iff_wheel : ArithmeticTransfer.SourceTransfer ↔ Nonempty Wheel :=
  ⟨weak_converse,fun ⟨M⟩ => M.source⟩

/-- If the observation does not increase, a refinement owned by the old
level cannot make every remaining cell easier than that level. -/
theorem persists {I : Type} {k : ℕ} (S : Set Query) (test : Query → I)
    (visible : Descends S (view k) test) (h : Clash S (view k)) :
    ∃ i, Clash {x | x ∈ S ∧ test x = i} (view k) := by
  obtain ⟨x,hx,y,hy,a,b,e⟩ := h
  exact ⟨test x,x,⟨hx,rfl⟩,y,⟨hy,(visible x hx y hy e).symm⟩,a,b,e⟩
end
end LevelLaw
