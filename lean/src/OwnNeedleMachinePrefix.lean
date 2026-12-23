import OwnNeedleMachine

/-! The prefix through the last delimiter cell can be simulated
before making any private probe. This saves exactly 2|p|+3 rounds:
the physical marker, the doubled word, and the two separator bits.
Earlier halts are retained by the absorbing output convention. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.TM
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k) (p : Bits)

private theorem motion (i : ℕ) (d : Dir3) : movePos i d≤i+1 := by
  cases d <;> simp [movePos]
  omega

theorem speed (c : Bits) (t : ℕ) : ((sim M p).state c t).pos≤t := by
  induction t with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Probe.state,Probe.step]
    split
    · exact ih.trans (Nat.le_succ _)
    exact (motion _ _).trans (Nat.succ_le_succ ih)

theorem independent (q : Memory M) (l : q.pos<2*p.length+3) (c b : Bits) :
    (sim M p).step c q=(sim M p).step b q := by
  have known (v w : Option Bool) : readAt p q.pos v=readAt p q.pos w := by
    cases pos : q.pos with
    | zero => rfl
    | succ i =>
      have small : i<(delimit p).length := by rw [delimit_length];omega
      simp only [readAt,ite_eq_left small]
  rw [Probe.step,Probe.step]
  split
  · rfl
  change action M p q _=action M p q _
  rw [action,action,known (c[(sim M p).ask q]?) (b[(sim M p).ask q]?)]

theorem public_state (c b : Bits) {t : ℕ} (l : t≤2*p.length+3) :
    (sim M p).state c t=(sim M p).state b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Probe.state,Probe.state,ih (by omega)]
    exact independent M p _ ((speed M p b t).trans_lt l) _ _

/-- The dummy second component used to precompute the starting
state is always empty, regardless of the actual private word. -/
def skip : Probe (Memory M) Bits :=
  {sim M p with boot:=(sim M p).state [] (2*p.length+3)}

theorem skip_state (c : Bits) (u : ℕ) :
    (skip M p).state c u=(sim M p).state c (2*p.length+3+u) := by
  induction u with
  | zero => exact public_state M p [] c le_rfl
  | succ u ih =>
    rw [Probe.state,ih,←Nat.add_assoc,Probe.state]
    rfl

theorem skipped {c : Bits} {t : ℕ} {f : Cfg k M.Q}
    (r : M.reachesIn t (M.initCfg (pair p c)) f)
    (stop : M.halted f) {y : Bits} (out : f.output.HasOutput y) :
    (skip M p).answer c (t-(2*p.length+3))=some y := by
  rw [Probe.answer,skip_state]
  exact (sim M p).frozen (at_halt M p r stop out)
    (show t≤2*p.length+3+(t-(2*p.length+3)) by omega)

/-- The saved rounds are exact, including the case of a decision
made before reaching the beginning of the private word. -/
theorem shifted_depth {c : Bits} {t : ℕ} {f : Cfg k M.Q}
    (r : M.reachesIn t (M.initCfg (pair p c)) f)
    (stop : M.halted f) {y : Bits} (out : f.output.HasOutput y) :
    (skip M p).depth c=t-(2*p.length+3) := by
  obtain ⟨upper,e,_⟩ := (skip M p).exact (skipped M p r stop out)
  rw [Probe.answer,skip_state] at e
  have old : (sim M p).answer c (2*p.length+3+(skip M p).depth c)=some y := e
  have lower := ((sim M p).exact old).1
  rw [depth_eq M p r stop out] at lower
  omega

theorem computes_at {F : Bits → Bits} {T : ℕ → ℕ} (h : M.ComputesInTime F T)
    (c : Bits) :
    (skip M p).answer c (T (pair p c).length-(2*p.length+3))=some (F (pair p c)) := by
  obtain ⟨f,t,le,r,stop,out⟩ := h (pair p c)
  exact (skip M p).frozen (skipped M p r stop out) (Nat.sub_le_sub_right le _)

theorem computes_shift {F : Bits → Bits} {T : ℕ → ℕ} (h : M.ComputesInTime F T) :
    ∃ (σ : Type) (P : Probe σ Bits), ∀ c : Bits,
      P.answer c (T (pair p c).length-(2*p.length+3))=some (F (pair p c)) :=
  ⟨Memory M,skip M p,computes_at M p h⟩

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.public_state
#print axioms CoastlineQ.Own.Needle.skipped
#print axioms CoastlineQ.Own.Needle.shifted_depth
#print axioms CoastlineQ.Own.Needle.computes_shift
