import CacheRun
import Complexitylib.Classes.P.Defs

/-! The reset below specifies an entry configuration mathematically.
It is not a constant-cost tape operation. The separate executable
simulation at the end includes the entire linear copying cost. -/
namespace KnotRoundTrip.Next.Cache
open Complexity
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k)

open TM (retargetInputStarted retargetInputStartedCfg)
variable {n : ℕ} {x : W} {L : Language} {T : ℕ → ℕ}

def restart (c : State M) (R : TM n) : Cfg (n+1) (retargetInputStarted R).Q :=
  ⟨(retargetInputStarted R).qstart,c.input,
    fun j => if j.val<n then blank else ⟨1,(c.work (Fin.last k)).cells⟩,blank⟩
theorem restored {c : State M} (s : saved M x c) (R : TM n) :
    restart M c R=retargetInputStartedCfg R x c.input := by
  unfold restart
  rw [s.2]
  rfl

def reports (R : TM n) (c : Cfg n R.Q) (T : ℕ) (b : Bool) :=
  ∃ r t, t≤T ∧ R.reachesIn t c r ∧ R.halted r ∧ r.output.cells 1=Γ.ofBool b

theorem unique {R : TM n} {c : Cfg n R.Q} {m t : ℕ} {u v : Bool}
    (h : reports R c t u) (q : reports R c m v) : u=v := by
  obtain ⟨x,i,_,a,s,p⟩ := h
  obtain ⟨y,j,_,b,w,g⟩ := q
  have e := le_antisymm (R.reachesIn_le_halt a b w) (R.reachesIn_le_halt b a s)
  subst j
  rw [TM.reachesIn_right_unique a b,g] at p
  cases u <;> cases v <;> first | rfl | contradiction

theorem virtual (R : TM n) (u : R.DecidesInTime L T)
    {t : ℕ} {c : State M} (h : (machine M).reachesIn t ((machine M).initCfg x) c)
    (p : x.length+1≤t) :
    reports (retargetInputStarted R) (restart M c R) (T x.length) (decide (x∈L)) := by
  rw [restored M (after M h p)]
  obtain ⟨y,m,b,r,v,l,d⟩ := TM.retargetInputStarted_decidesVirtual R u x c.input
  refine ⟨y,m,b,r,v,?_⟩
  by_cases a : x∈L
  · rw [l a,decide_eq_true a];rfl
  rw [d a,decide_eq_false a];rfl

theorem real (R : TM n) (u : R.DecidesInTime L T) (z : W) :
    reports (machine R) ((machine R).initCfg z) (clock T z.length) (decide (z∈L)) := by
  obtain ⟨y,m,b,r,v,l,d⟩ := decides R u z
  refine ⟨y,m,b,r,v,?_⟩
  by_cases a : z∈L
  · rw [l a,decide_eq_true a];rfl
  rw [d a,decide_eq_false a];rfl

theorem precise (R : TM n) (u : R.DecidesInTime L T)
    {t : ℕ} {c : State M} (h : (machine M).reachesIn t ((machine M).initCfg x) c)
    (p : x.length+1≤t) (b : Bool) :
    (reports (retargetInputStarted R) (restart M c R) (T x.length) b ↔ b=decide (x∈L)) ∧
    (reports (machine R) ((machine R).initCfg x) (clock T x.length) b ↔ b=decide (x∈L)) := by
  have j := virtual M R u h p
  have k := real R u x
  exact ⟨⟨fun r => unique r j,fun e => e.symm ▸ j⟩,⟨fun r => unique r k,fun e => e.symm ▸ k⟩⟩

theorem poly {d : ℕ} (v : BigO T (·^d)) : ∃ e : ℕ, BigO (clock T) (·^e) := by
  obtain ⟨p,r⟩ := v.pow_polynomial_bound
  refine ⟨_,BigO.of_polynomial_bound (2*Polynomial.X+3+p) ?_⟩
  intro m
  simpa [clock] using Nat.add_le_add_left (r m) (2*m+3)

def physical {n : ℕ} (A : TM (n+1)) :=
  (∀ x : W, ∀ i<x.length, ∃! t, ∃ c,
    A.reachesIn t (A.initCfg x) c ∧ c.input.head=i+1) ∧
  ∀ x : W, ∀ t c, A.reachesIn t (A.initCfg x) c →
    c.input.head=min t (x.length+1) ∧ (x.length+1≤t →
      (c.work (Fin.last n)).cells=(Tape.init (x.map Γ.ofBool)).cells)

theorem schedule : physical (machine M) :=
  ⟨fun x _ => once M x,fun _ _ _ e => ⟨head M e,fun l => (after M e l).2⟩⟩

theorem criterion (L : Language) :
    L∈P ↔ ∃ n d : ℕ, ∃ A : TM (n+1), ∃ T : ℕ → ℕ,
      BigO T (·^d) ∧ A.DecidesInTime L T ∧ physical A := by
  constructor
  · intro t
    obtain ⟨d,r,M,u,h,v⟩ := Set.mem_iUnion.mp t
    obtain ⟨e,f⟩ := poly v
    exact ⟨r,e,machine M,clock u,f,decides M h,schedule M⟩
  rintro ⟨n,d,A,T,p,t,_⟩
  exact Set.mem_iUnion.mpr ⟨d,n+1,A,T,t,p⟩
end
end KnotRoundTrip.Next.Cache
