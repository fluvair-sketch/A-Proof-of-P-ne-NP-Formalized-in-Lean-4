import OwnPublishControl

/-! Terminal-only ONE commands imply that every active prefix
of a fresh run has no ONE at cell one. If output markers are also
excluded and the head stays parked, a rejecting run contains no
ONE command at all, even one masked by a marker. -/
namespace CoastlineQ.Own.Publish
open Complexity Complexity.TM
open scoped Classical
noncomputable section

variable {j : ℕ} {M : TM j} {c f : Cfg j M.Q} {x : List Bool} {t u : ℕ}

abbrev command (M : TM j) (c : Cfg j M.Q) :=
  (M.δ c.state c.input.read (fun i => (c.work i).read) c.output.read).2.2.1

private theorem not_one (o : Tape) (w : Γw) (d : Dir3)
    (old : o.cells 1≠Γ.one) (no : w≠Γw.one) :
    (o.writeAndMove w.toΓ d).cells 1≠Γ.one := by
  rw [Tape.writeAndMove,Tape.move_cells]
  simp only [Tape.write]
  split
  · exact old
  simp only [Function.update_apply]
  split
  · cases w <;> first | contradiction | decide
  exact old

theorem Clean.preserve (h : Clean M) (r : M.reachesIn t c f)
    (old : c.output.cells 1≠Γ.one) (live : f.state≠M.qhalt) : f.output.cells 1≠Γ.one := by
  induction r with
  | zero => exact old
  | @step c z t f e r ih =>
    have still : z.state≠M.qhalt := by
      cases r with
      | zero => exact live
      | step m _ => exact M.state_ne_qhalt_of_step m
    apply ih _ live
    have go := M.state_ne_qhalt_of_step e
    rw [TM.step,ite_eq_right go] at e
    obtain rfl := (Option.some.inj e).symm
    exact not_one _ _ _ old (fun m => still (h _ _ _ _ go m))

theorem Clean.prefix (h : Clean M) (r : M.reachesIn t (M.initCfg x) c)
    (live : c.state≠M.qhalt) : c.output.cells 1≠Γ.one :=
  h.preserve r (by change Γ.blank≠Γ.one;decide) live

structure Safe (M : TM j) : Prop where
  clean : Clean M
  marker : ∀ q i w, (M.δ q i w Γ.start).2.2.1≠Γw.one
  direction : ∀ q i o w, (M.δ q i w o).2.2.2.2.2=idleDir o

private theorem idle_head (o : Tape) (w : Γw) (wf : o.StartInvariant) (low : o.head≤1) :
    (o.writeAndMove w.toΓ (idleDir o.read)).head=1 := by
  by_cases zero : o.head=0
  · have mark : o.read=Γ.start := by rw [Tape.read,zero];exact wf.1
    rw [mark,idleDir_start,Tape.writeAndMove,Tape.move,Tape.write_head,zero]
  have ne := wf.read_ne_start (by omega)
  rw [idleDir,ite_eq_right ne,Tape.writeAndMove,Tape.move,Tape.write_head]
  omega

private theorem Safe.head_aux (h : Safe M) (r : M.reachesIn t c f)
    (wf : c.output.StartInvariant) (le : c.output.head≤1) :
    f.output.head≤1 ∧ (0<t → f.output.head=1) := by
  induction r with
  | zero => exact ⟨le,fun z => (Nat.lt_irrefl _ z).elim⟩
  | @step c z n f s rest ih =>
    have go := M.state_ne_qhalt_of_step s
    have step : z.output.StartInvariant ∧ z.output.head=1 := by
      rw [TM.step,ite_eq_right go] at s
      rw [←Option.some.inj s]
      dsimp only
      rw [h.direction]
      exact ⟨wf.writeAndMove _ _,idle_head _ _ wf le⟩
    obtain ⟨l,e⟩ := ih step.1 step.2.le
    refine ⟨l,fun _ => ?_⟩
    cases n with
    | zero => cases rest; exact step.2
    | succ m => exact e (Nat.succ_pos _)

theorem Safe.head (h : Safe M) (r : M.reachesIn t (M.initCfg x) c) :
    c.output.head≤1 ∧ (0<t → c.output.head=1) :=
  h.head_aux r Tape.StartInvariant.init_nil (Nat.zero_le _)

theorem Safe.negative (h : Safe M) (r : M.reachesIn t (M.initCfg x) f) (halt : M.halted f)
    (no : f.output.cells 1≠Γ.one) (p : M.reachesIn u (M.initCfg x) c)
    (live : c.state≠M.qhalt) : command M c≠Γw.one := by
  intro one
  let a := M.δ c.state c.input.read (fun i => (c.work i).read) c.output.read
  have out : c.output.read≠Γ.start := by
    intro e
    unfold command at one
    rw [e] at one
    exact h.marker _ _ _ one
  have wf := (reachesIn_startInvariant p (Tape.StartInvariant.init_ofBool _)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil).2.2
  have head : c.output.head=1 := by
    have small := (h.head p).1
    have pos : c.output.head≠0 := fun e => out (by rw [Tape.read,e]; exact wf.1)
    omega
  have step : ∃ y, M.step c=some y := by rw [TM.step,ite_eq_right live]; exact ⟨_,rfl⟩
  obtain ⟨y,s⟩ := step
  have endNow : M.halted y := by
    rw [TM.step,ite_eq_right live] at s
    rw [←Option.some.inj s]
    exact h.clean _ _ _ _ live one
  have path := M.reachesIn_snoc p s
  have eq := le_antisymm (M.reachesIn_le_halt path r halt) (M.reachesIn_le_halt r path endNow)
  subst t
  obtain rfl := TM.reachesIn_right_unique path r
  apply no
  rw [TM.step,ite_eq_right live] at s
  rw [←Option.some.inj s]
  change (c.output.writeAndMove (command M c).toΓ a.2.2.2.2.2).cells 1=Γ.one
  rw [Tape.writeAndMove,Tape.move_cells,Tape.write,head,ite_eq_right (by decide : (1:ℕ)≠0)]
  simp only [Function.update_self,one,Γw.toΓ]

theorem safe (A : TM j) : Safe (machine A) := ⟨clean A,off_marker A,idle A⟩

theorem negative (A : TM j) {f c : Cfg (j+2) (machine A).Q}
    (r : (machine A).reachesIn t ((machine A).initCfg x) f) (halt : (machine A).halted f)
    (no : f.output.cells 1≠Γ.one) (p : (machine A).reachesIn u ((machine A).initCfg x) c)
    (live : c.state≠(machine A).qhalt) : command (machine A) c≠Γw.one :=
  (safe A).negative r halt no p live

end
end CoastlineQ.Own.Publish
#print axioms CoastlineQ.Own.Publish.Clean.prefix
#print axioms CoastlineQ.Own.Publish.Safe.head
#print axioms CoastlineQ.Own.Publish.negative
