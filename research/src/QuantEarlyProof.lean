import QuantEarlyData
import QuantTwoRows

/-! All original nonterminal implications are respected regardless
of the horizon. The early predicate certifies every terminal lookup
for every side before the selected horizon. Beyond that horizon it is
unconditionally permissive, even if a next head exceeds the width. -/
namespace CoastlineQ.Quant.Early
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

variable {P : Packet} {H : ℕ} {U : Finset Writable}
  {m : Meta P.D.toTM.Q} {t : ℕ} {a : Addr} {v : NativeJoin.Old}
  {ctrl : ℕ → Meta P.D.toTM.Q} {ink : ℕ → Writable → Γ}
  {A : BoolInv 2 P.D.toTM.Q}

structure Segment (P : Packet) (H : ℕ) (U : Finset Writable)
    (ctrl : ℕ → Meta P.D.toTM.Q) (ink : ℕ → Writable → Γ) : Prop where
  fit : Small P.w H U ctrl
  time : P.d<2^P.w
  init : ctrl 0=viewMeta P.cfg
  content : ink 0=viewCell P.cfg
  out : Writable.out 1∈U
  heads : ∀ j<H, Writable.work (ctrl j).workHead∈U ∧ Writable.out (ctrl j).outHead∈U
  step : ∀ j<H, (ctrl j).state≠P.D.toTM.qhalt →
    let w := ink j (.work (ctrl j).workHead)
    let o := ink j (.out (ctrl j).outHead)
    ctrl (j+1)=nextMeta P.D.toTM P.cfg.input.cells (ctrl j) w o ∧
    ∀ a, ink (j+1) a=nextCell P.D.toTM P.cfg.input.cells (ctrl j) w o a (ink j a)
  safe : ∀ j≤H, (ctrl j).state=P.D.toTM.qhalt → ink j (.out 1)≠Γ.one

def Reads (P : Packet) (H : ℕ) (U : Finset Writable)
    (ctrl : ℕ → Meta P.D.toTM.Q) (ink : ℕ → Writable → Γ) (A : BoolInv 2 P.D.toTM.Q) :=
  ∀ t m a v, NativeFits P.w t m a → (A t m a v=true ↔ Matches H U ctrl ink t m a v)

def stable (P : Packet) (H : ℕ) (C : RawCircuit) :=
  C.WellFormed (width P.w) ∧ Stop.inductiveOn P id (Raw.labels (width P.w) C) ∧
    ∀ j m a v, Stop.fires P j m a v → j<H →
      NativeJoin.prior (reader P id (Raw.labels (width P.w) C)) j m a v=true →
      dangerB a (Staged.contents P m a v)=false

theorem initial_fits (h : Segment P H U ctrl ink) (l : ∀ i, addressAtMost (2^P.w-1) (a i)) :
    NativeFits P.w 0 (viewMeta P.cfg) a := by
  obtain ⟨x,y,z⟩ := h.fit.heads 0 (Nat.zero_le _)
  rw [←h.init]
  have nz := Nat.two_pow_pos P.w
  exact ⟨Nat.two_pow_pos _,by omega,by omega,by omega,l⟩

theorem oldFits {r : Bits}
    (d : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v)) :
    NativeFits P.w t m a ∧ NativeFits P.w t m (NativeJoin.heads m) := by
  have small (o : ℕ) : readNatField r o P.w < 2^P.w := by
    unfold readNatField
    exact (Nat.fromBits_lt_pow_length _).trans_le
      (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  obtain ⟨l,_,x,y,z,_⟩ := closure_decoded_original_fields _ _ _ _ _ _ d
  have n : t<2^P.w := by rw [l];apply small
  have p : m.inputHead<2^P.w := by rw [x];apply small
  have q : m.workHead<2^P.w := by rw [y];apply small
  have k : m.outHead<2^P.w := by rw [z];apply small
  refine ⟨⟨n,p,q,k,Stop.closureBound d⟩,n,p,q,k,?_⟩
  intro i
  fin_cases i
  · exact Nat.le_sub_one_of_lt q
  · exact Nat.le_sub_one_of_lt k

theorem safe_step {r : Bits} (h : Segment P H U ctrl ink) (read : Reads P H U ctrl ink A)
    (d : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v))
    (go : m.state≠P.D.toTM.qhalt) (old : NativeJoin.prior A t m a v=true)
    (inj : distinctB a=true) (early : t<H) :
    A (t+1) (Staged.after P m v) a (Staged.contents P m a v)=true ∧
    ((Staged.after P m v).state=P.D.toTM.qhalt → dangerB a (Staged.contents P m a v)=false) := by
  obtain ⟨full,head⟩ := oldFits d
  have tgt : A t m a (fun i => v (.inl i))=true :=
    NativeJoin.prior_at old Sum.inl (fun _ _ z => z) ((distinctB_correct _).mp inj)
  obtain ⟨eq,vals⟩ := (read _ _ _ _ full).mp tgt early.le
  have mand := ((read _ _ _ _ head).mp (NativeJoin.heads_available old) early.le).2
  subst m
  obtain ⟨w,o⟩ := h.heads t early
  have vw : v (.inr false)=ink t (.work (ctrl t).workHead) := mand 0 w
  have vo : v (.inr true)=ink t (.out (ctrl t).outHead) := mand 1 o
  obtain ⟨next,changeCell⟩ := h.step t early go
  have same : Staged.after P (ctrl t) v=ctrl (t+1) := by
    rw [Staged.after,NativeJoin.future,vw,vo];exact next.symm
  have letters (i : Fin 2) (hit : a i∈U) :
      Staged.contents P (ctrl t) a v i=ink (t+1) (a i) := by
    rw [Staged.contents,vw,vo,show v (.inl i)=ink t (a i) from vals i hit];exact (changeCell _).symm
  rw [same]
  constructor
  · have fit : NativeFits P.w (t+1) (ctrl (t+1)) a := by
      obtain ⟨u,s,y⟩ := h.fit.heads (t+1) early
      have b := h.fit.fits
      exact ⟨by omega,by omega,by omega,by omega,full.2.2.2.2⟩
    exact (read _ _ _ _ fit).mpr fun _ => ⟨rfl,letters⟩
  · intro halted
    apply Bool.eq_false_iff.mpr
    intro danger
    obtain ⟨i,cell,one⟩ := (dangerB_correct _ _).mp danger
    have e := letters i (by rw [cell];exact h.out)
    rw [cell] at e
    exact h.safe _ early halted (e.symm.trans one)

theorem later (h : Segment P H U ctrl ink) (F : Bits → Bool)
    (read : Reads P H U ctrl ink (applyAt P.D P.w F)) (lt : t<P.d) (after : H≤t)
    (m : Meta P.D.toTM.Q) (v : Ink) (l : ∀ i, addressAtMost (2^P.w-1) (a i)) :
    applyAt P.D P.w F (t+1) m a v=true := by
  have time : t+1<2^P.w := Nat.lt_of_le_of_lt lt h.time
  have fit : NativeFits P.w (t+1) (Stop.project P.w m) a :=
    ⟨time,Nat.lt_succ_of_le (Stop.clipBound _ _) |>.trans_le (by omega),
      Nat.lt_succ_of_le (Stop.clipBound _ _) |>.trans_le (by omega),
      Nat.lt_succ_of_le (Stop.clipBound _ _) |>.trans_le (by omega),l⟩
  have ok := (read _ _ _ v fit).mpr fun le => False.elim (by omega)
  have eq := Stop.sameQuery P.D P.w (t+1) m a v
  rw [show Stop.clip P.w (t+1)=t+1 from Nat.fromBits_toBits time] at eq
  rw [applyAt,←eq]
  exact ok

theorem correct {C : RawCircuit} (h : Segment P H U ctrl ink)
    (wf : C.WellFormed (width P.w))
    (read : Reads P H U ctrl ink (reader P id (Raw.labels (width P.w) C))) :
    stable P H C := by
  let F := value id (Raw.labels (width P.w) C)
  refine ⟨wf,?_,?_⟩
  · intro r good
    have inner := good.2
    unfold Stop.interior at inner
    rw [same,testTrialBits]
    cases dec : decodeTrialBits (k:=2) P.w P.state r with
    | none => rfl
    | some z =>
      rw [dec] at inner
      cases z with
      | forbid => exact inner.elim
      | initial a =>
        simp only [testTrial]
        split
        · apply (read _ _ _ _ (initial_fits h (Stop.initialBound dec))).mpr
          intro _
          rw [h.init,h.content]
          exact ⟨rfl,fun _ _ => rfl⟩
        · rfl
      | closure t m a v =>
        apply (Stop.transition _ _ _ _ _ _).mpr
        intro act prior
        by_cases short : t<H
        · exact (safe_step h read dec act.2.1 prior act.2.2.1 short).1
        · exact later h F read act.1 (le_of_not_gt short) _ _ (Stop.closureBound dec)
  · rintro t m a v ⟨⟨r,_,d⟩,act,halt⟩ short prev
    exact (safe_step h read d act.2.1 prev act.2.2.1 short).2 halt

end
end CoastlineQ.Quant.Early
#print axioms CoastlineQ.Quant.Early.safe_step
#print axioms CoastlineQ.Quant.Early.later
#print axioms CoastlineQ.Quant.Early.correct
