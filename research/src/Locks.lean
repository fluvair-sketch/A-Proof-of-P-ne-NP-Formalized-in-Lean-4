import ProjectionGap

/-! # Turning missing cylinders into positive forced-control events

The word 'forced' in this module concerns controls of the generator, not
the next bit of the SAT query. The two are kept separate. Existence of a
nonempty set of compatible histories at full levels is an open premise.
-/
namespace Locks
open Tapes ProjectionGap
open scoped Classical
noncomputable section
variable (M : Loom)

def pinned (x : Duo) (i : ℕ) (b a : Bool) : Prop :=
  ∀ y ∈ M.pairs, same x y i → y b i ≠ a

/-- Every nonempty cylinder of viable paired histories admits a longer
prefix at which the chosen side is forced to abandon a specified option.
The conclusion holds for ALL surviving continuations at that prefix. -/
theorem next (pub : Public M) (x : Duo) (ok : x ∈ M.pairs) (k : ℕ) (b a : Bool) :
    ∃ y ∈ M.pairs, ∃ i ≥ k, same x y k ∧ pinned M y i b a := by
  let P (s : ℕ) := ∃ y ∈ M.pairs, same x y k ∧ agree (tail (x b) k a) (y b) (k+s)
  have init : P 0 := by
    refine ⟨x,ok,fun _ _ _ => rfl,fun i hi => ?_⟩
    exact ite_eq_left hi
  have stop : ∃ s, ¬ P s := by
    obtain ⟨n,le,no⟩ := hole M pub b (x b) k a
    refine ⟨n-k,?_⟩
    rintro ⟨y,hy,_,e⟩
    rw [Nat.add_sub_of_le le] at e
    exact no y e (hy n)
  let s := Nat.find stop
  have notP : ¬ P s := Nat.find_spec stop
  have pos : 0 < s := Nat.pos_of_ne_zero fun e => notP (e.symm ▸ init)
  have old : P (s-1) := Classical.byContradiction fun p =>
    (Nat.find_min stop (show s-1 < s by omega)) p
  obtain ⟨y,hy,hxy,sofar⟩ := old
  refine ⟨y,hy,k+(s-1),by omega,hxy,?_⟩
  intro z hz sameyz used
  apply notP
  refine ⟨z,hz,combine hxy (shorter sameyz (by omega)),?_⟩
  intro i hi
  by_cases early : i < k+(s-1)
  · exact (sofar i early).trans (sameyz b i early)
  · have e : i = k+(s-1) := by omega
    subst i
    rw [tail,ite_eq_right (by omega),used]

/-- Locked events persist upon any further compatible extension. -/
theorem persists {x y : Duo} {i : ℕ} {b a : Bool} (pin : pinned M x i b a)
    (e : same x y i) : pinned M y i b a :=
  fun z hz h => pin z hz (combine e h)

/-- A single finite pair of compatible histories simultaneously supports
an arbitrary finite list of alternating challenges. The slot schedule is
allowed to repeat, or to prescribe any order of sides and disallowed moves. -/
theorem schedule (pub : Public M) (h : M.pairs.Nonempty) (test : ℕ → Bool × Bool) (n : ℕ) :
    ∃ y ∈ M.pairs, ∃ time : Fin n → ℕ, StrictMono time ∧
      ∀ j : Fin n, pinned M y (time j) (test j).1 (test j).2 := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x,hx,f,inc,old⟩ := ih
    let k := Finset.univ.sup f + 1
    have earlier (j : Fin n) : f j < k := Nat.lt_succ_of_le (Finset.le_sup (f:=f) (Finset.mem_univ j))
    obtain ⟨y,hy,i,le,e,new⟩ := next M pub x hx k (test n).1 (test n).2
    let g (j : Fin (n+1)) := if lt : j.val < n then f ⟨j.val,lt⟩ else i
    refine ⟨y,hy,g,?_,?_⟩
    · intro a b lt
      have hlt : a.val < b.val := lt
      unfold g
      rw [dite_eq_left (show a.val < n by omega)]
      split
      · exact inc hlt
      · exact (earlier _).trans_le le
    · intro j
      unfold g
      split
      next lt => exact persists M (old ⟨j.val,lt⟩) (shorter e (earlier _).le)
      next no => rw [show j.val = n by omega];exact new
end
end Locks
