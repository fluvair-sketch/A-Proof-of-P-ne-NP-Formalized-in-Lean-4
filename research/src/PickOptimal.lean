import PickQueries

/-! Tight bounds for the same task and same original rows. The
exhaustive tree is a finite comparison, not a polynomial program. -/
namespace KnotRoundTrip.Next.Shore.Pick.Probes
open Complexity
open scoped Classical
noncomputable section
variable {n k m : ℕ} {s : W} {u v : Key m}

def board (v : Key m) := Overall.fixed (List.ofFn v)
def visible (v : Key m) (i : Fin m) :=
  SAT.Assignment.get (Elevator.Middle.col false (board v)) i.val

theorem seen (v : Key m) (i : Fin m) : visible v i=v i := by
  rw [visible,board,Overall.fixed,(Overall.actual _ _).1]
  simp [SAT.Assignment.get,i.isLt]
theorem comes_from (v : Key m) :
    ∃ x∈SAT.ThreeSAT.language, Overall.compress x=board v :=
  ⟨_,Overall.yes _,Overall.hit _⟩

theorem build (F : Key m → W) (l : k≤m) (base : Key m) :
    ∃ T : Plan (Fin m), cost T≤k ∧
      ∀ v, (∀ i : Fin m, k≤ i.val → v i=base i) → run (visible v) T=F v := by
  induction k generalizing base with
  | zero =>
    refine ⟨.done (F base),le_rfl,fun v h => ?_⟩
    have t : v=base := funext fun i => h _ (Nat.zero_le _)
    rw [t];rfl
  | succ k ih =>
    let i : Fin m := ⟨k,l⟩
    obtain ⟨a,x,p⟩ := ih (Nat.le_of_succ_le l) (Function.update base i false)
    obtain ⟨b,y,q⟩ := ih (Nat.le_of_succ_le l) (Function.update base i true)
    refine ⟨.ask i a b,by rw [cost];omega,fun v t => ?_⟩
    have w (j : Fin m) (z : k≤j.val) : v j=(Function.update base i (v i)) j := by
      by_cases f : j=i
      · subst j;simp
      rw [Function.update_of_ne f]
      have d : j.val≠k := fun e => f (Fin.ext e)
      exact t j (by omega)
    rw [run,seen]
    cases h : v i with
    | false => rw [h] at w;exact p _ w
    | true => rw [h] at w;exact q _ w

theorem visible_cost (e : shell m s) :
    ∃ T : Plan (Fin m), solves visible T ∧ cost T=m := by
  obtain ⟨T,l,u⟩ := build (fun v : Key m => fixedFrame m s (List.ofFn v)) le_rfl (fun _ => false)
  have q : solves visible T := by
    intro v
    rw [u v (by intro i k;omega)]
    exact release e v
  exact ⟨T,q,le_antisymm l (binary q)⟩

open Finset
theorem lookup (e : shell m s) (U : Finset (Key m)) (p : U.Nonempty) :
    ∃ T : Plan W, cost T+1≤U.card ∧ ∀ v∈U, success v (run (test v) T) := by
  induction U using Finset.induction_on with
  | empty => simp at p
  | @insert v U f ih =>
    let r := fixedFrame m s (List.ofFn v)
    have g : success v r := release e v
    rw [card_insert_of_notMem f]
    by_cases l : U.Nonempty
    · obtain ⟨a,d,u⟩ := ih l
      refine ⟨.ask r a (.done r),by simp [cost];omega,fun w h => ?_⟩
      rw [run]
      split
      · next t => exact of_decide_eq_true t
      next t =>
        rcases mem_insert.mp h with rfl|b
        · exact (t (decide_eq_true g)).elim
        exact u _ b
    rw [not_nonempty_iff_eq_empty.mp l]
    refine ⟨.done r,by simp [cost],fun w h => ?_⟩
    rw [mem_singleton.mp h];exact g

theorem row_cost (e : shell m s) :
    ∃ T : Plan W, solves (test (m:=m)) T ∧ cost T+1=2^m := by
  obtain ⟨T,w,g⟩ := lookup e univ univ_nonempty
  have p : solves (test (m:=m)) T := fun v => g _ (mem_univ _)
  exact ⟨T,p,le_antisymm (by simpa [Key] using w) (blind p)⟩
theorem sharp (m : ℕ) :
    page m∈Q ∧ (∀ v : Key m, (∃ x∈SAT.ThreeSAT.language, Overall.compress x=board v) ∧
      fit m (badge (List.ofFn v)) ∧ ¬honest m (badge (List.ofFn v))) ∧
    (∃ T : Plan (Fin m), solves visible T ∧ cost T=m) ∧
    (∃ T : Plan W, solves (test (m:=m)) T ∧ cost T+1=2^m) := by
  obtain ⟨s,e⟩ := frames m
  exact ⟨admits _,fun v => ⟨comes_from _,by simpa using fixed_cost (List.ofFn v)⟩,
    visible_cost e,row_cost e⟩
end
end KnotRoundTrip.Next.Shore.Pick.Probes
