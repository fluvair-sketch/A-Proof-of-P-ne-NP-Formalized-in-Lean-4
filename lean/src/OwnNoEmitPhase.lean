import OwnAuthorTableData
import OwnMacroCost

/-! Once the genuine SCATTER1 state has been reached, no new action
can be installed until another GATHER sentinel. The library's exact
decision-point theorem rules that out for the rest of this macro. -/
namespace CoastlineQ.Own.NoEmit
open Complexity Complexity.TM Complexity.NTM.SingleTape
open Macro (Physical atStep)
open scoped Classical
noncomputable section

variable {k M t i : ℕ} {Q : Type} {N : NTM k} {z : Physical N} {c f : Cfg k N.Q}

def Quiet (j : Fin k) : SimQ k Q → Prop
  | SimQ.scatter1 d => (d.2.1 j).1 ≠ Γw.one
  | _ => True

private def Safe (j : Fin k) : SimQ k Q → Prop
  | SimQ.rewind d => (d.2.1 j).1 ≠ Γw.one
  | s => Quiet j s

private theorem quiet_of_safe {j : Fin k} {s : SimQ k Q} (ok : Safe j s) : Quiet j s := by
  rcases s with _|_|_|_|_|_|_ <;> trivial

private theorem forward (j : Fin k) (d : Scatter1Data k Q) (a w b : Γ)
    (old : (d.2.1 j).1 ≠ Γw.one) :
    Safe j (scatter1Step d a w b).1 := by
  obtain ⟨q,act,out,di,u,v,p,rc,lm,flag,mat⟩ := d
  simp only [scatter1Step]
  (repeat' split) <;> trivial

private theorem preserve (N : NTM k) (j : Fin k) (s : SimQ k N.Q)
    (a : Γ) (work : Fin 1 → Γ) (b : Γ)
    (old : Safe j s) (skip : ∀ d, s = SimQ.gather d → work 0 ≠ Γ.blank) :
    Safe j (simDelta N false s a work b).1 := by
  rcases s with q|d|d|d|d|d|u
  · simp only [simDelta]
    split <;> trivial
  · obtain ⟨y,e⟩ := gatherStep_fst_eq_gather_of_ne_blank N false d a (work 0) b (skip d rfl)
    rw [simDelta,e]
    trivial
  · obtain ⟨q,act,out,di,x,y,rc⟩ := d
    simp only [simDelta,NTM.SingleTape.rewindStep]
    split <;> exact old
  · exact forward j d a (work 0) b old
  · rcases scatter2Step_fst_eq_scatter2_or_commit d a (work 0) b with ⟨_,e⟩|⟨_,e⟩ <;>
      rw [simDelta,e] <;> trivial
  · obtain ⟨q,x,y,d,i,o⟩ := d
    trivial
  cases u
  trivial

private theorem advance (j : Fin k) (hc : Corr N M z c) (live : c.state ≠ N.qhalt)
    (old : Safe j (atStep N z i).state) (lt : i < macroLen k M) (past : 1+3*k*M < i) :
    Safe j (atStep N z (i+1)).state := by
  let y := atStep N z i
  have skip (d : GatherData k N.Q) (state : y.state = SimQ.gather d) :
      (y.work 0).read ≠ Γ.blank := by
    intro blank
    have hk : 1 ≤ k := Nat.le_trans (Nat.succ_pos j.val) j.isLt
    have eq := (macroStep_decision_point_iff N hk hc live false i lt).mp
      ⟨⟨d,state⟩,blank⟩
    omega
  rw [Gather.plus N z i 1]
  change Safe j ((NTM.singleTapeSim N).trace 1 (fun _ => false) y).state
  erw [NTM.trace]
  by_cases stop : y.state = (NTM.singleTapeSim N).qhalt
  · erw [ite_eq_left stop]
    exact old
  erw [ite_eq_right stop]
  exact preserve N j y.state y.input.read (fun a => (y.work a).read) y.output.read old skip
  exact fun _ => false

private theorem returning (j : Fin k) {n : ℕ} (h : Gather.Returning N n z) (le : i ≤ n) :
    Quiet j (atStep N z i).state := by
  obtain ⟨⟨q,act,out,di,a,b,rc⟩,st⟩ := h.state
  have e := rewind_sweep_states N false q act out di a b rc z n st h.head
    h.clear h.input h.output i le
  unfold atStep
  rw [e]
  trivial

def write (N : NTM k) (j : Fin k) (c : Cfg k N.Q) :=
  (N.δ false c.state c.input.read (fun j => (c.work j).read) c.output.read).2.1 j

theorem macro_quiet (j : Fin k) (hc : Corr N M z c) (live : c.state ≠ N.qhalt)
    (no : write N j c ≠ Γw.one) (time : i ≤ macroLen k M) :
    Quiet j (atStep N z i).state := by
  have hk : 1 ≤ k := Nat.le_trans (Nat.succ_pos j.val) j.isLt
  let cut := 1+3*k*M+1+blockStart k (M+1)
  by_cases early : i < cut
  · by_cases first : i = 0
    · subst i
      change Quiet j z.state
      rw [hc.state]
      trivial
    by_cases scan : i ≤ 1+3*k*M
    · obtain ⟨d,rfl⟩ : ∃ d, i = 1+d := ⟨i-1,by omega⟩
      obtain ⟨q,a,b,o,p,r,u,st,_⟩ := (Gather.sweep hk hc live (i := d) (by omega)).state
      rw [st]
      trivial
    obtain ⟨d,rfl⟩ : ∃ d, i = 1+3*k*M+1+d := ⟨i-(1+3*k*M+1),by omega⟩
    have le : d ≤ 3*k*M := by unfold cut at early; rw [Gather.end_cell] at early; omega
    rw [Gather.plus N z (1+3*k*M+1) d,Gather.plus N z (1+3*k*M) 1]
    exact returning j (Gather.sentinel (Gather.sweep hk hc live le_rfl)) le
  have start : Safe j (atStep N z cut).state := by
    unfold atStep cut
    rw [(run_to_scatter1 N hc live false).1]
    exact no
  have all (d : ℕ) (le : cut+d ≤ macroLen k M) : Safe j (atStep N z (cut+d)).state := by
    induction d with
    | zero => exact start
    | succ d ih =>
      rw [← Nat.add_assoc]
      exact advance j hc live (ih (by omega)) (by omega) (by unfold cut; omega)
  have last := all (i-cut) (by omega)
  rw [Nat.add_sub_of_le (le_of_not_gt early)] at last
  exact quiet_of_safe last

end
end CoastlineQ.Own.NoEmit
#print axioms CoastlineQ.Own.NoEmit.macro_quiet
