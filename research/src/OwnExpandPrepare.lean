import OwnExpandPrint

/-! Installation on tape 2, leaving the final output and the extra
decision tapes parked and blank. The two scratch registers are no
longer inspected after the ordinary composition boundary. -/
namespace CoastlineQ.Own.Expand
open Complexity Complexity.TM
open Pace (raw ready parked)
open scoped Classical
noncomputable section

variable (c j : ℕ)

abbrev drive (j : ℕ) := Fin.castAdd j (Fin.last 2)
abbrev bank {j : ℕ} (i : Fin j) := Fin.natAdd 3 i
abbrev Work (j : ℕ) := Fin (3+j) → Tape
def prepare := (printer c).retargetOutput.liftTM j

structure Loaded (x y : List Bool) (w : Work j) (i o : Tape) : Prop where
  orig : i=ready x
  virtual : w (drive j)=ready y
  blank : ∀ r : Fin j, w (bank r)=parked
  fresh : o=parked

theorem bank_ge (i : Fin j) : ¬(bank i).val<3 := by change ¬3+i.val<3;omega
theorem bank_extra (i : Fin j) : extraIdx (bank i) (Nat.le_of_not_gt (bank_ge j i))=i := by
  apply Fin.ext
  change 3+i.val-3=i.val
  omega

theorem Loaded.edge {x y : List Bool} {w : Work j} {i o : Tape} (l : Loaded j x y w i o) :
    Loaded j x y (fun r => transitionTape (w r)) (transitionInput i) (transitionTape o) := by
  constructor
  · rw [l.orig]
    exact transitionInput_eq_self (Tape.init_ofBool_move_right_read_ne_start x)
  · rw [l.virtual]
    exact transitionTape_eq_self (Tape.init_ofBool_move_right_read_ne_start y)
  · intro r
    rw [l.blank]
    exact transitionTape_eq_self (by decide)
  rw [l.fresh]
  exact transitionTape_eq_self (by decide)

theorem opening (x : List Bool) :
    (printer c).retargetOutput.step ((printer c).retargetOutput.initCfg x)=
      some ((printer c).retargetCfg (scan c x [])) := by
  rw [scan,←nilReg,TM.step,ite_eq_right (show ((printer c).retargetOutput.initCfg x).state ≠
    (printer c).retargetOutput.qhalt from by change (Mode.boot : Mode c)≠.stop;intro h;cases h)]
  refine congrArg some (Cfg.ext rfl rfl ?_ rfl)
  funext i
  fin_cases i <;> rfl

theorem ready_run (x : List Bool) (hc : 0<c) :
    ∃ f, (prepare c j).reachesIn (duration c x.length) ((prepare c j).initCfg x) f ∧
      (prepare c j).halted f ∧ Loaded j x (page c x) f.work f.input f.output := by
  obtain ⟨z,path,halt,input,output⟩ := print c x hc
  let P := printer c
  have pos : 0<duration c x.length := Nat.succ_pos _
  have run : P.retargetOutput.reachesIn (duration c x.length) (P.retargetOutput.initCfg x)
      (P.retargetCfg z) := by
    obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [e] at path ⊢
    cases path with
    | step h rest =>
      rw [initial c x] at h
      obtain rfl := Option.some.inj h
      exact .step (opening c x) (P.retargetOutput_reachesIn_retargetCfg_frame rest)
  have full := P.retargetOutput.liftTM_reachesIn_initCfg_of_pos j x pos run
  refine ⟨_,full,halt,input,?_,?_,rfl⟩
  · exact (P.retargetOutput.liftCfg_work_lt j (P.retargetCfg z) (drive j)
      (by change 2<3;decide)).trans ((P.retargetCfg_work_last z).trans output)
  intro i
  exact P.retargetOutput.liftCfg_work_ge j _ _ (Nat.le_of_not_gt (bank_ge j i))

end
end CoastlineQ.Own.Expand
#print axioms CoastlineQ.Own.Expand.ready_run
