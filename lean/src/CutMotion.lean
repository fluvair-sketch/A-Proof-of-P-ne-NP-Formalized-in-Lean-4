import CutRead

/-! Each admitted transfer below the cut is a literal sample of
the unique execution, including both target cells as well as the
two compulsory read heads. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

def follows (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Loc) (v : Old) :=
  m=states P t ∧ ∀ i, v i=data P t (extendAddr m a i)

theorem before (d : decodeTrialBits P.w P.state r=some (.closure t m a v))
    (ok : Staged.active P t m a v)
    (seen : ∀ (b : Addr) w, NativeFits P.w t m b → A t m b w=true → Known P t m b w)
    (old : prior A t m a v=true) :
    follows P t m a v := by
  obtain ⟨f,g⟩ := Early.oldFits (P:=P) d
  have l : A t m a (fun i => v (.inl i))=true :=
    prior_at old Sum.inl (fun _ _ z => z) ((distinctB_correct _).mp ok.2.2.1)
  obtain ⟨p,q⟩ := seen _ _ f l
  have z := (seen _ _ g (heads_available old)).2
  refine ⟨p,?_⟩
  rintro (i|b)
  · exact q i
  cases b
  · exact z 0
  exact z 1

theorem hit (h : follows P t m a v) (g : m.state≠P.D.toTM.qhalt) :
    P.D.toTM.reachesIn t P.cfg (frame P t) ∧
    P.D.toTM.step (frame P t)=some (frame P (t+1)) := by
  have live : ¬ P.D.toTM.halted (frame P t) := by
    apply show (frame P t).state≠P.D.toTM.qhalt from
      fun eq => g ((congrArg Meta.state h.1).trans eq)
  exact ⟨reached t live,moving live⟩

theorem next (base : Limited P B) (p : follows P t m a v) (l : m.state≠P.D.toTM.qhalt) :
    Known P (t+1) (Staged.after P m v) a (Staged.contents P m a v) := by
  obtain ⟨_,g⟩ := hit p l
  obtain ⟨_,q,r⟩ := exactLocalStep g (fields P base.1 t).1
  obtain ⟨e,h⟩ := p
  subst m
  have w := h (.inr false)
  have o := h (.inr true)
  unfold Staged.after CoastlineQ.NativeJoin.future Staged.contents
  rw [w,o]
  refine ⟨q.symm,fun i => ?_⟩
  dsimp only
  rw [h (.inl i)]
  exact (r (a i)).symm

theorem no_danger (neg : Negative P.D P.w P.d P.cfg) {v : Ink} (p : Known P t m a v)
    (l : m.state=P.D.toTM.qhalt) : dangerB a v=false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨i,r,u⟩ := (dangerB_correct _ _).mp h
  have yes := p.2 i
  rw [r,u] at yes
  exact safe neg t ((congrArg Meta.state p.1).symm.trans l) yes.symm

theorem fits (base : Limited P B) (cap : B+j<2^P.w) (s : t≤j)
    (e : ∀ i, addressAtMost (2^P.w-1) (a i)) {v : Ink}
    (p : Known P t m a v) : NativeFits P.w t m a := by
  obtain ⟨_,x,y,z⟩ := fields P base.1 t
  rw [p.1];unfold states
  exact ⟨by omega,by omega,by omega,by omega,e⟩

end
end KnotRoundTrip.Next.Shore.Cut
