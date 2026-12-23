import OwnTime

/-! The fixed word cannot be a projection of the actual computation
at *any* time. A matching snapshot would lead to a genuine positive
halt in exactly five original steps. -/
namespace CoastlineQ.Own.Truth
open Complexity Complexity.TM
open KnotRoundTrip.Next
open Coast.Native
open PNPBlueprint.FixedAlternation
open Control (Lift)
open scoped Classical
noncomputable section

variable {B M : TM 1} (L : Lift B M)

def embed (c : Cfg 1 B.Q) : Cfg 1 M.Q := ⟨L.f c.state,c.input,c.work,c.output⟩

theorem step {c d : Cfg 1 B.Q} (h : B.step c=some d) : M.step (embed L c)=some (embed L d) := by
  have ne := B.state_ne_qhalt_of_step h
  have live : L.f c.state≠M.qhalt := fun e => ne (L.inj (e.trans L.halt.symm))
  have row := L.row c.state c.input.read (c.work 0).read c.output.read ne
  have eq : (fun _ : Fin 1 => (c.work 0).read)=(fun i => (c.work i).read) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [eq] at row
  rw [TM.step,ite_eq_right ne] at h
  rw [←Option.some.inj h]
  simp only [TM.step,embed,ite_eq_right live,row]

theorem transport {c d : Cfg 1 B.Q} {n : ℕ} (p : B.reachesIn n c d) :
    M.reachesIn n (embed L c) (embed L d) := by
  induction p with
  | zero => exact .zero
  | step h _ ih => exact .step (step L h) ih

def earns (M : TM 1) (c : Cfg 1 M.Q) :=
  ∃ f, M.reachesIn 5 c f ∧ M.halted f ∧ f.output.cells 1=Γ.one

theorem inherit_run {c : Cfg 1 B.Q} (h : earns B c) : earns M (embed L c) := by
  obtain ⟨f,p,b,v⟩ := h
  exact ⟨_,transport L p,(congrArg L.f (show f.state=B.qhalt from b)).trans L.halt,v⟩

theorem five (j : ℕ) (i w o : Tape) (hi : i.read≠Γ.start) (ho : o.StartInvariant)
    (atOne : o.head=1) (h : w.read=Γ.one) (l : (w.move .right).read=Γ.zero) :
    earns (writePackedVerdictTM j) (verdictCfg j 1 0 Γ.blank false i w o) := by
  have safe : o.read≠Γ.start := ho.2 _ atOne.ge
  have hi' : i.move (idleDir i.read)=i := by simp [idleDir,hi,Tape.move]
  have ho' : transitionTape o = o := transitionTape_eq_self safe
  have hc : w.read≠Γ.start := by rw [h];decide
  have hl : (w.move .right).read≠Γ.start := by rw [l];decide
  have work := writeAndMove_readBack w hc .right
  have work' : transitionTape (w.move .right)=w.move .right := transitionTape_eq_self hl
  unfold transitionTape at ho' work'
  simp only [Γw.toΓ] at ho' work' work
  have first : (writePackedVerdictTM j).step (verdictCfg j 1 0 Γ.blank false i w o)=
      some (verdictCfg j 2 0 w.read false i (w.move .right) o) := by
    simp [TM.step,verdictCfg,writePackedVerdictTM,Γw.toΓ,hi',ho',work]
  have bit : decide (NTM.SingleTape.decSymΓ w.read (w.move .right).read=Γ.one)=true := by
    rw [h,l];rfl
  have second : (writePackedVerdictTM j).step (verdictCfg j 2 0 w.read false i (w.move .right) o)=
      some (verdictCfg j 3 0 Γ.blank true i (w.move .right) o) := by
    simp [TM.step,verdictCfg,writePackedVerdictTM,Γw.toΓ,hi',ho',work',bit]
  obtain ⟨final,yes⟩ := packedVerdict_commit j true i _ hi hl 1 o atOne ho
  exact ⟨_,.step first (.step second final),rfl,yes⟩

variable {j : ℕ} (A : TM j)

theorem lifted (i w o : Tape) (hi : i.read≠Γ.start) (ho : o.StartInvariant)
    (atOne : o.head=1) (h : w.read=Γ.one) (l : (w.move .right).read=Γ.zero) :
    earns (machine A).toTM ⟨(zones A).readHi,i,fun _ => w,o⟩ := by
  have d := inherit_run (Control.ordinary (packedPacketReplayTM A) _) (five j i w o hi ho atOne h l)
  have a := inherit_run (Control.fused cleanupReplayTM _) d
  have b := inherit_run (Control.ordinary nativePacketPrepTM _) a
  exact inherit_run (Control.dense (nativePackedCompilerTM A)) b

theorem five_more {c : Cfg 1 (machine A).toTM.Q}
    (valid : c.input.StartInvariant ∧ c.output.StartInvariant)
    (m : Park.header A=viewMeta c)
    (v : ∀ i, ink i=viewCell c (high (verdictAddr j) i)) :
    earns (machine A).toTM c := by
  have state : c.state=(zones A).readHi := (congrArg Meta.state m).symm
  have inHead : c.input.head=Park.origin A := (congrArg Meta.inputHead m).symm
  have work : (c.work 0).head=verdictAddr j := (congrArg Meta.workHead m).symm
  have one : c.output.head=1 := (congrArg Meta.outHead m).symm
  have hi : c.input.read≠Γ.start := valid.1.2 _ (by rw [inHead];exact Nat.succ_pos _)
  have h : (c.work 0).read=Γ.one := by rw [Tape.read,work];exact (v 1).symm
  have l : ((c.work 0).move .right).read=Γ.zero := by
    change (c.work 0).cells ((c.work 0).head+1)=Γ.zero
    rw [work];exact (v 0).symm
  have e : (⟨(zones A).readHi,c.input,fun _ => c.work 0,c.output⟩ : Cfg 1 (machine A).toTM.Q)=c :=
    Cfg.ext state.symm rfl (funext fun i => by rw [Subsingleton.elim i 0]) rfl
  exact e ▸ lifted A c.input (c.work 0) c.output hi valid.2 one h l

theorem unique {M : TM 1} {a b c : Cfg 1 M.Q} {u v : ℕ}
    (h : M.reachesIn u c a) (g : M.reachesIn v c b) (ha : M.halted a) (hb : M.halted b) : a=b := by
  induction h generalizing v b with
  | zero =>
    cases g with
    | zero => rfl
    | step s _ => exact (M.state_ne_qhalt_of_step s ha).elim
  | step s _ ih =>
    cases g with
    | zero => exact (M.state_ne_qhalt_of_step s hb).elim
    | step z rest =>
      rw [s] at z
      obtain rfl := Option.some.inj z
      exact ih rest ha hb

theorem absent (x : Qualified A) (t : ℕ) :
    ¬ActualTraceInv (machine A).toTM (packet A x).cfg t (Park.header A) (high (verdictAddr j)) ink := by
  rintro ⟨c,p,m,v⟩
  have fresh := reachesIn_startInvariant (rawCompiler_checkpoint_run A (Shore.suffix x.val))
    (Tape.StartInvariant.init_ofBool _) (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil
  have r := (probeExact_iff _ _ _ _).mp p
  obtain ⟨i,_,o⟩ := reachesIn_startInvariant r fresh.1 fresh.2.1 fresh.2.2
  obtain ⟨f,s,h,yes⟩ := five_more A ⟨i,o⟩ m v
  obtain ⟨_,_,u,halt,no⟩ := (Own.legal A x).2.trace
  have e := unique u ((machine A).toTM.reachesIn_trans r s) halt h
  exact no (e.symm ▸ yes)

end
end CoastlineQ.Own.Truth
#print axioms CoastlineQ.Own.Truth.five
#print axioms CoastlineQ.Own.Truth.five_more
#print axioms CoastlineQ.Own.Truth.absent
