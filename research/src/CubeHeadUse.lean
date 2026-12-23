import CubeHeadPatch

/-! Rejecting the augmented code requires an active KEEP at the very
first step. Its mandatory head premise is literally the restored word.
The argument checks raw trials, not only reachable transitions. -/
namespace KnotRoundTrip.Next.Saturation.Head
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open NativeJoin (heads letters prior Old)
open scoped Classical
noncomputable section
variable {P : Packet} {C G : RawCircuit} {t : ℕ} {r : W}

def room (P : Packet) := ∃ n, metaAtMost n (viewMeta P.cfg) ∧ n+P.d<2^P.w

theorem first_fits (h : room P) {a : Addr} (v : ∀ i, addressAtMost (2^P.w-1) (a i)) :
    NativeFits P.w 0 (viewMeta P.cfg) a := by
  obtain ⟨_,⟨u,f,g⟩,l⟩ := h
  exact ⟨Nat.two_pow_pos _,by omega,by omega,by omega,v⟩

theorem first_heads (h : room P) : NativeFits P.w 0 (viewMeta P.cfg) (startPair P) := by
  apply first_fits h
  obtain ⟨B,⟨_,w,o⟩,l⟩ := h
  intro i
  fin_cases i
  · change (viewMeta P.cfg).workHead≤2^P.w-1
    omega
  change (viewMeta P.cfg).outHead≤2^P.w-1
  omega

theorem start_succeeds (h : room P) (safe : Stop.safeStart P)
    (old : held P C) (fix : augmented P C G)
    {a : Addr} (d : decodeTrialBits (k:=2) P.w P.state r=some (.initial a)) :
    testTrial P.D.toTM P.cfg P.d (inv P G) (.initial a)=true := by
  simp only [testTrial]
  split
  · rename_i diff
    apply (augmented_read fix _ _ _ _).mpr
    by_cases key : a=startPair P
    · subst a
      exact .inr rfl
    exact .inl ((old _ _ _ _ (first_fits h (Stop.initialBound d))).mpr
      ⟨rfl,key,fun l => safe l _ diff⟩)
  rfl

theorem end_succeeds (h : room P) (safe : Stop.safeStart P) (wide : P.D.w<P.w)
    (old : held P C) (fix : augmented P C G)
    {m : Meta P.D.toTM.Q} {a : Addr} {v : Ink}
    (d : decodeTrialBits (k:=2) P.w P.state r=some (.forbid t m a v)) :
    testTrial P.D.toTM P.cfg P.d (inv P G) (.forbid t m a v)=true := by
  simp only [testTrial]
  split
  · rename_i active
    have no : inv P G t m a v≠true := by
      intro hit
      rcases (augmented_read fix _ _ _ _).mp hit with e | same
      · exact forbid old active.2.1 active.2.2.2 (Stop.forbidBound d) e
      have l (x) : Stop.clip P.w x<2^P.w :=
        (Stop.clipBound _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
      have fits : NativeFits P.w (Stop.clip P.w t) (Stop.project P.w m) a :=
        ⟨l _,l _,l _,l _,Stop.forbidBound d⟩
      obtain ⟨_,ctrl,addr,ink⟩ := Coast.Native.injective wide fits (first_heads h)
        ((Stop.sameQuery ..).trans same)
      have halt : P.cfg.state=P.D.toTM.qhalt :=
        (congrArg Meta.state ctrl).symm.trans active.2.1
      have danger := active.2.2.2
      rw [addr,ink,safe halt _ (distinct P)] at danger
      contradiction
    rw [Bool.eq_false_iff.mpr no];rfl
  rfl

def uses (P : Packet) (r : W) :=
  ∃ (a : Addr) (v : Old),
    decodeTrialBits (k:=2) P.w P.state r=some (.closure 0 (viewMeta P.cfg) a v) ∧
    Staged.active P 0 (viewMeta P.cfg) a v ∧
    letters (v (.inr false)) (v (.inr true))=Staged.initial P (startPair P)

theorem first_use (h : room P) (safe : Stop.safeStart P) (wide : P.D.w<P.w)
    (old : held P C) (fix : augmented P C G)
    (missed : ¬clears P.D P.w P.d P.cfg P.state G r) : uses P r := by
  change ¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P G) r=true at missed
  rw [testTrialBits] at missed
  cases d : decodeTrialBits (k:=2) P.w P.state r with
  | none => rw [d] at missed;exact (missed rfl).elim
  | some trial =>
    rw [d] at missed
    cases trial with
    | initial a => exact (missed (start_succeeds h safe old fix d)).elim
    | forbid t m a v => exact (missed (end_succeeds h safe wide old fix d)).elim
    | closure t m a v =>
      have bad := mt (Stop.transition P (inv P G) t m a v).mpr missed
      push Not at bad
      have ok := NativeJoin.heads_available bad.2.1
      have target := ((augmented_read fix _ _ _ _).mp ok).resolve_left
        (cannot_hold old (Early.oldFits d).2 _)
      obtain ⟨rfl,rfl,_,ink⟩ := Coast.Native.injective wide (Early.oldFits d).2 (first_heads h) target
      exact ⟨a,v,d,bad.1,ink⟩

end
end KnotRoundTrip.Next.Saturation.Head
