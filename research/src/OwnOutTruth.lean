import OwnOutControl
import OwnOutPin
import OwnDonorTripleData

/-! The writable head on OUT always reads the old packet up to
the very last nonterminal predecessor. This holds separately for
every position, without ever granting extra slots to the prover. -/
namespace CoastlineQ.Own.Output
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant AllBack Backward Witnesses Lineage
open scoped Classical
noncomputable section
variable {j : ℕ} (A : TM j)

theorem uniform : ∃ k, ∀ x : Qualified A, affordable (packet A x) k := by
  obtain ⟨k,g⟩ := OutPrint.linear (machine A)
  refine ⟨k,fun x => make (P:=packet A x) (F:=OutControl.colors A)
    (OutControl.law A) (start A x) (OutControl.init A x.val) ?_⟩
  exact fun r l => g _ _ _ _ _ (Own.legal A x).1.fit l

theorem low {c : ℕ} (p : 0<c) :
    ∃ N, ∀ x : Qualified A, N≤length A x → anchored (packet A x) (reach c (length A x)) := by
  obtain ⟨k,u⟩ := uniform A
  obtain ⟨N,h⟩ := Growth.beats (16*c) (by omega) (2048*(4*k+1)) 1
  refine ⟨N,fun x l => price (Size.clock A x) (u x) ?_⟩
  apply le_trans _ (h _ l)
  rw [pow_one]
  ring_nf
  omega

variable {A} {x : Qualified A} {U : Qualified A → Prop} {t h b : ℕ}
    {a : Addr} {z : Row (packet A x)}

theorem stable_read (fam : Family A x U) (step : Kept (packet A x) (jointly (packet A x) b) t h a z)
    (pin : anchored (packet A x) b) (y : Qualified A)
    (hit : present A U t z.ctrl y)
    (equal : (packet A y).cfg.output.cells z.ctrl.outHead=(packet A x).cfg.output.cells z.ctrl.outHead) :
    cells A t y (.out z.ctrl.outHead)=z.old (.inr true) := by
  obtain ⟨mem,path,header⟩ := hit
  obtain ⟨k,ok⟩ := uniform A
  have d : (packet A y).d=(packet A x).d := by
    rw [Size.deadline,Size.deadline,fam.same y mem]
  have w : (packet A y).w=(packet A x).w := by rw [Size.clock,Size.clock,fam.same y mem]
  have e := (Early.oldFits step.dec).1.2.2.2.1
  have time : t≤(packet A y).d := step.active.1.le.trans_eq d.symm
  have good := Own.legal A y
  have live : (atTime A t y).state≠(machine A).toTM.qhalt :=
    fun f => step.active.2.1 ((congrArg Meta.state header).trans f)
  have r := true_value (ok y) good.1 good.2 path time live
    (r:=z.ctrl.outHead) (by rw [w];exact e)
  exact r.trans (equal.trans (old_out pin step).symm)

theorem third {f : Cfg 1 (machine A).toTM.Q} {d : Bool}
    (pin : anchored (packet A x) b)
    (hit : Conflict (packet A x) (jointly (packet A x) b) t h a z f d) :
    d=false := by
  obtain ⟨_,paid⟩ := uniform A
  exact work_only pin (paid x) (Own.legal A x).1 (Own.legal A x).2 hit

theorem walk_work {τ H : ℕ} (pin : anchored (packet A x) b)
    (w : AllBack.Walk A x τ H b) (j : Fin 2) (i : ℕ) (bound : i≤H) :
    WorkPair (w.node j i).a := by
  induction i with
  | zero =>
    rw [w.root]
    intro k
    fin_cases k <;> exact ⟨_,rfl⟩
  | succ i ih =>
    have s := ih (by omega)
    rcases (w.edge j i bound).route with ⟨_,r⟩|⟨f,d,bad,r⟩
    · rw [r];exact s
    have eq := third pin bad
    subst d
    rw [r]
    intro k
    fin_cases k
    · exact s _
    exact ⟨_,rfl⟩

end
end CoastlineQ.Own.Output
#print axioms CoastlineQ.Own.Output.low
#print axioms CoastlineQ.Own.Output.stable_read
#print axioms CoastlineQ.Own.Output.walk_work
