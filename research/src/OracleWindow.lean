import OracleFP

/-! A finite code is allowed adaptive oracle queries. The duration
bounds the length of every query, including malformed or repeated
ones. There is no restriction on the oracle or its other answers. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open Relative (W fast)
open scoped Classical
noncomputable section
open OracleCompile (Code Job renameCfg encode)
variable {r k : ℕ}

def tick (C : Code r k) (A : BooleanOracle) : ℕ → OracleCfg r (Fin k) → Bool
  | 0,x => decide (x.output.cells 1=Γ.one)
  | t+1,x => tick C A t (C.advance x (A x.query.oracleQuery))

theorem advance_bound (C : Code r k) (b : Bool) (x : OracleCfg r (Fin k)) :
    (C.advance x b).query.head≤x.query.head+1 := by
  rw [OracleCompile.Code.advance]
  split
  · exact Nat.le_succ _
  split
  · exact Nat.le_succ _
  exact Tape.head_writeAndMove_le _ _ _

theorem depends {A B : BooleanOracle} (C : Code r k) (t : ℕ) (x : OracleCfg r (Fin k))
    (h : ∀ w : W, w.length < x.query.head+t → A w=B w) :
    tick C A t x=tick C B t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [tick,tick,h x.query.oracleQuery (by rw [Tape.length_oracleQuery];omega)]
    apply ih
    intro w p
    have b := advance_bound C (B x.query.oracleQuery) x
    exact h w (by omega)

variable {M : OracleTM r} (A : BooleanOracle) (e : M.Q ≃ Fin k)
theorem stable {x : OracleCfg r M.Q} (h : M.halted x) (t : ℕ) :
    tick (encode M e) A t (renameCfg e x)=decide (x.output.cells 1=Γ.one) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [tick,OracleCompile.halt_code e h];exact ih

theorem emulated {x y : OracleCfg r M.Q} {s t : ℕ} (p : M.reachesIn A s x y)
    (h : M.halted y) (v : s≤t) :
    tick (encode M e) A t (renameCfg e x)=decide (y.output.cells 1=Γ.one) := by
  induction p generalizing t with
  | zero => exact stable A e h _
  | step m _ ih =>
    cases t
    · omega
    next t =>
      rw [tick]
      have u := OracleCompile.step_code e m
      exact (congrArg (tick (encode M e) A t) u).trans (ih h (by omega))

def time (j : Job) (n : ℕ) := j.coeff*(n+1)^j.exponent
def test (j : Job) (A : BooleanOracle) (z : W) :=
  tick j.code A (time j z.length) (OracleCfg.init j.code.start z)

theorem local_test {A B : BooleanOracle} {j : Job} {z : W}
    (h : ∀ w : W, w.length<time j z.length → A w=B w) :
    test j A z=test j B z := by
  apply depends
  intro w v;apply h
  change w.length<0+time j z.length at v
  simpa using v

theorem from_det {V : Language} (h : fast A V) :
    ∃ j : Job, ∀ z : W, test j A z=true ↔ z∈V := by
  obtain ⟨r,M,c,d,m⟩ := Relative.clock h
  let k := Fintype.card M.Q
  let e : M.Q ≃ Fin k := Fintype.equivFin _
  let j : Job := ⟨0,c,d,r,k,encode M e⟩
  refine ⟨j,fun z => ?_⟩
  obtain ⟨y,t,l,p,v,u,g⟩ := m z
  have q : test j A z=decide (y.output.cells 1=Γ.one) :=
    emulated A e p v l
  rw [q,decide_eq_true_eq]
  refine ⟨fun yes => ?_,u⟩
  by_contra z
  rw [g z] at yes;contradiction

end
end KnotRoundTrip.Next.OracleControl
