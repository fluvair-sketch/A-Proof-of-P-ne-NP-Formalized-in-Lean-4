import OracleFP

/-! Materialize the list of complete configurations, one per
transition. Exactly the answers in its query log suffice to replay
the very same configurations, not merely the final YES/NO bit. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
variable {n : ℕ}

inductive Track (N : OracleTM n) (A : BooleanOracle) :
    OracleCfg n N.Q → OracleCfg n N.Q → List (OracleCfg n N.Q) → Prop where
  | stop (x) : Track N A x x []
  | step {x y z u} (s : N.step A x=some y) (t : Track N A y z u) :
      Track N A x z (x::u)

def writes (N : OracleTM n) : List (OracleCfg n N.Q) → List W
  | [] => []
  | x::u => if (N.queryTransition x.state).isSome
    then x.query.oracleQuery::writes N u else writes N u

variable {N : OracleTM n} {A B : BooleanOracle} {x y z : OracleCfg n N.Q}
    {u : List (OracleCfg n N.Q)}

theorem record {t : ℕ} (h : N.reachesIn A t x y) :
    ∃ u, Track N A x y u ∧ u.length=t := by
  induction h with
  | zero => exact ⟨_,.stop _,rfl⟩
  | step s _ ih =>
    obtain ⟨u,p,rfl⟩ := ih;exact ⟨_,.step s p,rfl⟩

theorem path (h : Track N A x y u) : N.reachesIn A u.length x y := by
  induction h with
  | stop => exact .zero
  | step s _ ih => exact .step s ih

theorem repeat_run (h : Track N A x y u) (e : ∀ w∈writes N u, B w=A w) :
    Track N B x y u := by
  induction h with
  | stop => exact .stop _
  | @step x y z u s t ih =>
    have k : ∀ w∈writes N u, B w=A w := by
      intro w v
      apply e
      rw [writes];split
      · exact List.mem_cons_of_mem _ v
      exact v
    refine .step ?_ (ih k)
    cases q : N.queryTransition x.state with
    | none =>
      simpa only [OracleTM.step,q] using s
    | some p =>
      have r := e x.query.oracleQuery (by simp [writes,q])
      simpa only [OracleTM.step,q,r] using s

theorem unique_halt {s t : ℕ}
    (a : N.reachesIn A s x y) (b : N.reachesIn A t x z) (c : N.halted y) (d : N.halted z) :
    y=z := by
  induction a generalizing z t with
  | zero =>
    cases b with
    | zero => rfl
    | step e _ =>
      rw [OracleTM.step,ite_eq_left c] at e
      contradiction
  | step u _ ih =>
    cases b with
    | zero =>
      rw [OracleTM.step,ite_eq_left d] at u
      contradiction
    | step e m =>
      cases Option.some.inj (u.symm.trans e)
      exact ih m c d

theorem once (M : TM n) {x y : OracleCfg n (printer M).Q} {u : List (OracleCfg n (printer M).Q)}
    (h : Track (printer M) A x y u) : (writes (printer M) u).length≤1 ∧
      (x.state=Phase.done → writes (printer M) u=[]) ∧
      (∀ b, x.state=Phase.send b → writes (printer M) u=[]) := by
  induction h with
  | stop => simp [writes]
  | @step x y z u s t ih =>
    have ne : x.state≠Phase.done := by
      intro v
      rw [OracleTM.step,ite_eq_left (show x.state=(printer M).qhalt from v)] at s
      contradiction
    have q : (printer M).queryTransition x.state=branch x.state := rfl
    change ((writes (printer M) (x::u)).length≤1) ∧ _
    rw [writes,q]
    refine ⟨?_,fun a => (ne a).elim,?_⟩
    · split
      · rename_i g
        have k : x.state=Phase.ask := by
          cases e : x.state <;> rw [e] at g <;> first | rfl | contradiction
        rw [OracleTM.step,q,k] at s
        simp only [printer,branch,reduceCtorEq,ite_false] at s
        have ys := congrArg (fun c : OracleCfg n (printer M).Q => c.state) (Option.some.inj s).symm
        change y.state=(if A x.query.oracleQuery then Phase.send true else Phase.send false) at ys
        split at ys <;> rw [ih.2.2 _ ys] <;> exact Nat.le_refl 1
      exact ih.1
    intro b e
    have d : y.state=Phase.done := by
      rw [OracleTM.step,q,e] at s
      simp only [printer,branch,reduceCtorEq,ite_false] at s
      exact congrArg (fun c : OracleCfg n (printer M).Q => c.state) (Option.some.inj s).symm
    rw [e,ih.2.1 d]
    rfl

end
end KnotRoundTrip.Next.OracleControl
