import OracleChange

/-! Every finite stage has equal relative classes, whatever finite
errors it has already preserved. Larger stages can force a new
error for every machine description up to any prescribed index. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open OracleCompile (Job)

structure Stage (U : BooleanOracle) where
  A : BooleanOracle
  cut : ℕ
  publicPart : exposes U A
  equal : det A=nondet A

variable {U : BooleanOracle}
def start (U : BooleanOracle) : Stage U :=
  ⟨build U,0,public_read U,(positive U).1⟩
def seed {T : BooleanOracle} (k : ℕ) (p : exposes U T) : Stage U :=
  ⟨fill T k,k,keeps p k,filled _ _⟩
def quiet (s : Stage U) : Stage U := {s with cut:=s.cut+1}
def grows (s t : Stage U) := s.cut≤t.cut ∧ sameTo s.cut s.A t.A
def pinned (s : Stage U) (j : Job) (m : ℕ) :=
  ∃ n>m, budget j n≤s.cut ∧ misses j n s.A

variable {s t v : Stage U} {j : Job} {m : ℕ}

theorem grows.refl (s : Stage U) : grows s s := ⟨le_rfl,fun _ _ => rfl⟩
theorem grows.trans (p : grows s t) (q : grows t v) : grows s v :=
  ⟨p.1.trans q.1,p.2.chain q.2 p.1⟩
theorem carries (h : pinned s j m) (p : grows s t) : pinned t j m := by
  obtain ⟨n,l,b,x⟩ := h
  exact ⟨n,l,b.trans p.1,preserved x b p.2⟩

theorem one (s : Stage U) (j : Job) (m : ℕ) : ∃ t, grows s t ∧ pinned t j m := by
  obtain ⟨n,l,c⟩ := beyond j (max s.cut m)
  obtain ⟨h,r⟩ := max_lt_iff.mp l
  obtain ⟨B,u,d,a⟩ := alter s.publicPart h c
  let k := budget j n
  have le : s.cut ≤ k := h.le.trans ((Nat.le_succ _).trans (le_max_left _ _))
  exact ⟨seed k u,⟨le,d.chain (before B k) le⟩,n,r,le_rfl,preserved a le_rfl (before B k)⟩

def swept (s : Stage U) (m k : ℕ) := ∀ j : Job, j.number<k → pinned s j m

theorem many (s : Stage U) (m k : ℕ) : ∃ t, grows s t ∧ swept t m k := by
  induction k with
  | zero => exact ⟨s,grows.refl _,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    obtain ⟨t,g,o⟩ := ih
    by_cases c : ∃ j : Job, j.number=k
    · obtain ⟨i,p⟩ := c
      obtain ⟨r,d,f⟩ := one t i m
      refine ⟨r,g.trans d,fun j l => ?_⟩
      by_cases e : j.number=k
      · rw [Job.number_injective (e.trans p.symm)];exact f
      exact carries (o _ (by omega)) d
    exact ⟨t,g,fun j l => o j (by have a : j.number≠k := fun x => c ⟨_,x⟩;omega)⟩

def stepAt (s : Stage U) (k : ℕ) (b : Bool) : Stage U :=
  if b then (many (quiet s) k (k+1)).choose else quiet s

theorem next_ok (s : Stage U) (k : ℕ) (b : Bool) :
    grows s (stepAt s k b) ∧ s.cut < (stepAt s k b).cut ∧
    (b=true → swept (stepAt s k b) k (k+1)) := by
  have q : grows s (quiet s) := ⟨Nat.le_succ _,fun _ _ => rfl⟩
  cases b
  · exact ⟨q,Nat.lt_succ_self _,fun h => (Bool.false_ne_true h).elim⟩
  have r := (many (quiet s) k (k+1)).choose_spec
  exact ⟨q.trans r.1,r.1.1,fun _ => r.2⟩

end
end KnotRoundTrip.Next.OracleControl
