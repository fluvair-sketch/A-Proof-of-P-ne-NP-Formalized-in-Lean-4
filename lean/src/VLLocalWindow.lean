import VLLocalTensor

/-!
For each fixed remaining depth, its bounded failure test is in P.
No negative oracle occurs in the implementation. A common complete
level therefore sees all these short failures, uniformly in length.
-/
namespace VerifierLift.Local
noncomputable section
open scoped Classical
open Complexity
open LivePairs (Query view yes)
open Source (Word)
variable {u v : Query} {j k d : ℕ}

def early (d : ℕ) (u : Query) := height u≤d ∧ ¬yes u

theorem zero : early 0 u ↔ height u=0 ∧ usable u := by
  constructor
  · rintro ⟨h,a⟩
    exact ⟨Nat.eq_zero_of_le_zero h,local_no a⟩
  · rintro ⟨e,b⟩
    exact ⟨e.le,mt (last e).mpr (b e)⟩

theorem advance (d : ℕ) (u : Query) :
    early (d+1) u ↔ early 0 u ∨
      (0<height u ∧ early d (next u false) ∧ early d (next u true)) := by
  constructor
  · rintro ⟨h,b⟩
    rcases Nat.eq_zero_or_pos (height u) with z|p
    · exact Or.inl ⟨z.le,b⟩
    have q (i : Bool) : early d (next u i) :=
      ⟨by have := down p i;omega,mt (parent _) b⟩
    exact Or.inr ⟨p,q false,q true⟩
  · rintro (⟨h,a⟩|⟨p,⟨l,a⟩,⟨r,b⟩⟩)
    · exact ⟨by omega,a⟩
    · exact ⟨by have := down p false;omega,fun t => (split p t).elim a b⟩

theorem short_fp (d : ℕ) {f : Word → Query} (a : Readable f) :
    FPPred (fun z => early d (f z)) := by
  have leaf : FPPred (fun z => early 0 (f z)) :=
    ((FPPred.le a.time (UnaryFn.const 0)).and a.ends).of_iff fun _ => by simp [zero]
  induction d generalizing f with
  | zero => exact leaf
  | succ d ih =>
    have s (b : Bool) : FPPred (fun z => early d (next (f z) b)) := by
      apply ih (a.add b)
      exact ((FPPred.le (a.add b).time (UnaryFn.const 0)).and
        (a.add b).ends).of_iff fun _ => by simp [zero]
    exact (leaf.or ((FPPred.lt (UnaryFn.const 0) a.time).and
      ((s false).and (s true)))).of_iff fun _ => (advance _ _).symm

theorem detects (d : ℕ) :
    ∃ k, ∀ u v, view k u=view k v → (early d u ↔ early d v) := by
  let P : Language := {z | early d (pairFst z,pairSnd z)}
  have r : Readable (fun z => (pairFst z,pairSnd z)) := ⟨pairFst_mem_FP,pairSnd_mem_FP⟩
  have fast : P∈Complexity.P := FPPred.mem_P (short_fp d r)
  obtain ⟨k,t⟩ := (FixedTests.test_iff P).mp fast
  refine ⟨k,fun u v eq => ?_⟩
  have h := t.constant_on_types (u:=pair u.1 u.2) (v:=pair v.1 v.2) eq
  simpa only [P,Set.mem_setOf_eq,pairFst_pair,pairSnd_pair,decide_eq_decide] using h

def grade (d : ℕ) (u : Query) : ℕ :=
  if yes u then d else min d (height u)

theorem grade_le (d : ℕ) (u : Query) : grade d u≤d := by
  unfold grade;split <;> omega

theorem smaller (lt : j<d) : grade d u≤j ↔ early j u := by
  unfold grade early
  split
  · next h => simp [h,lt.not_ge]
  · next h => simp [h,lt.not_ge]

theorem visible (d : ℕ) :
    ∃ K, ∀ k≥K, ∀ u v, view k u=view k v → grade d u=grade d v := by
  choose f hf using detects
  let K := (Finset.range d).sup f
  have le (k : ℕ) (lo : K≤k) (u v : Query) (eq : view k u=view k v) :
      grade d u ≤ grade d v := by
    by_cases lt : grade d v<d
    · have l : f (grade d v) ≤ k :=
        (Finset.le_sup (f:=f) (Finset.mem_range.mpr lt)).trans lo
      exact (smaller lt).mpr ((hf _ _ _ (LivePairs.lower l eq)).mpr
        ((smaller lt).mp le_rfl))
    · exact (grade_le _ _).trans (by omega)
  exact ⟨K,fun k lo u v eq => le_antisymm (le k lo u v eq) (le k lo v u eq.symm)⟩

end
end VerifierLift.Local
