import OracleCantor

/-! Characterize the full deterministic oracle time convention
on the fixed length question. We check halting as well as the
zero output on negative instances. No partial machine can pass. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open OracleCompile (Code Job renameCfg encode)
variable {r k : ℕ}

abbrev cell (r k : ℕ) := OracleCfg r (Fin k)
def execute (C : Code r k) (A : BooleanOracle) : ℕ → cell r k → cell r k
  | 0,x => x
  | t+1,x => execute C A t (C.advance x (A x.query.oracleQuery))

theorem uses {A B : BooleanOracle} (C : Code r k) (t : ℕ) (x : cell r k)
    (h : ∀ w : W, w.length < x.query.head+t → A w=B w) :
    execute C A t x=execute C B t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [execute,execute,h x.query.oracleQuery (by rw [Tape.length_oracleQuery];omega)]
    apply ih
    intro w p
    have b := advance_bound C (B x.query.oracleQuery) x
    exact h w (by omega)

variable {M : OracleTM r} (A : BooleanOracle) (e : M.Q ≃ Fin k)
theorem resting {x : OracleCfg r M.Q} (h : M.halted x) (t : ℕ) :
    execute (encode M e) A t (renameCfg e x)=renameCfg e x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [execute,OracleCompile.halt_code e h];exact ih

theorem reaches {x y : OracleCfg r M.Q} {s t : ℕ} (p : M.reachesIn A s x y)
    (h : M.halted y) (v : s≤t) :
    execute (encode M e) A t (renameCfg e x)=renameCfg e y := by
  induction p generalizing t with
  | zero => exact resting A e h _
  | step m _ ih =>
    cases t
    · omega
    next t =>
      rw [execute]
      exact (congrArg (execute (encode M e) A t) (OracleCompile.step_code e m)).trans
        (ih h (by omega))

def correctCell (C : Code r k) (q : cell r k) (b : Bool) :=
  q.state=C.halt ∧ q.output.cells 1=Γ.ofBool b

theorem returns {x : OracleCfg r M.Q} {t : ℕ} {b : Bool}
    (p : correctCell (encode M e) (execute (encode M e) A t (renameCfg e x)) b) :
    ∃ y s, s≤t ∧ M.reachesIn A s x y ∧ M.halted y ∧ y.output.cells 1=Γ.ofBool b := by
  induction t generalizing x with
  | zero => exact ⟨x,0,le_rfl,.zero,e.injective p.1,p.2⟩
  | succ t ih =>
    cases a : M.step A x with
    | none =>
      have h := OracleTM.step_eq_none_iff_halted.mp a
      rw [resting A e h] at p
      exact ⟨x,0,Nat.zero_le _,.zero,h,p.2⟩
    | some y =>
      have v := OracleCompile.step_code e a
      have u : execute (encode M e) A (t+1) (renameCfg e x)=
          execute (encode M e) A t (renameCfg e y) :=
        congrArg (execute (encode M e) A t) v
      rw [u] at p
      obtain ⟨z,s,l,d,h,b⟩ := ih p
      exact ⟨z,s+1,Nat.succ_le_succ l,.step a d,h,b⟩

def checkAt (j : Job) (x : W) (A : BooleanOracle) :=
  correctCell j.code
    (execute j.code A (time j x.length) (OracleCfg.init j.code.start x))
    (decide (changes A x.length))
def machineJob (M : OracleTM r) (e : M.Q ≃ Fin k) (c d : ℕ) : Job :=
  ⟨0,c,d,r,k,encode M e⟩
def genuine (j : Job) := ∃ (r k : ℕ) (M : OracleTM r) (e : M.Q ≃ Fin k) (c d : ℕ),
  j=machineJob M e c d

theorem all_checks (c d : ℕ) :
    (∀ x, checkAt (machineJob M e c d) x A) ↔
      M.DecidesInTime A (probe A) (fun n => c*(n+1)^d) := by
  have same (x : W) :
      checkAt (machineJob M e c d) x A ↔ correctCell (encode M e)
        (execute (encode M e) A (c*(x.length+1)^d) (renameCfg e (M.initCfg x)))
        (decide (x∈probe A)) := Iff.rfl
  constructor
  · intro f x
    obtain ⟨y,s,l,r,h,o⟩ := returns A e ((same x).mp (f x))
    refine ⟨y,s,l,r,h,?_⟩
    rw [o]
    by_cases q : x∈probe A <;> simp [q,Γ.ofBool]
  intro f x
  obtain ⟨y,s,l,r,h,p,q⟩ := f x
  apply (same x).mpr
  rw [reaches A e r h l]
  refine ⟨congrArg e h,?_⟩
  change y.output.cells 1=_
  by_cases u : x∈probe A
  · simpa [u,Γ.ofBool] using p u
  simpa [u,Γ.ofBool] using q u

theorem checked :
    probe A∈det A ↔ ∃ j, genuine j ∧ ∀ x, checkAt j x A := by
  constructor
  · intro h
    obtain ⟨n,N,c,d,v⟩ := BarrierRoundTrip.Relative.clock h
    let e := Fintype.equivFin N.Q
    exact ⟨_,⟨_,_,N,e,c,d,rfl⟩,(all_checks A e c d).mpr v⟩
  rintro ⟨_,⟨n,k,N,e,c,d,rfl⟩,h⟩
  obtain ⟨v,g⟩ := ((PolyBound.const c).mul
    ((PolyBound.id.add (PolyBound.const 1)).pow d)).bigO
  exact ⟨n,v,N,_,g,(all_checks A e c d).mp h⟩

end
end KnotRoundTrip.Next.OracleControl
