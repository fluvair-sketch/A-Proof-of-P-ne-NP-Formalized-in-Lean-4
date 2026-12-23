import CubeMaskGuard

/-! Every source with a live first transition has a fixed mandatory
semantic omission. The rest of the INIT errors can still encode an
arbitrary formula. No answer or correctness property of that source
is used to arrange this family. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Feedback.Native (demand)
open scoped Classical
noncomputable section
variable {P : Packet} {C : RawCircuit} {w t n j pad : ℕ} {M : TM j} {x r : W}

def guardAt (P : Packet) (x : W) := omitted P.D P.w x
def banned (P : Packet) (x : W) (a : Addr) := a=Head.startPair P ∨ enabled P.w x a

theorem active (z : M.qstart≠M.qhalt) (pad : ℕ) :
    (Select.packet M pad).cfg.state≠(machine M).toTM.qhalt := by
  let s := M.initCfg (Shore.page M pad)
  have init : s.state≠M.qhalt := z
  obtain ⟨a,step⟩ : ∃ a, M.step s=some a := by rw [TM.step,ite_eq_right init];exact ⟨_,rfl⟩
  have first : M.reachesIn 1 s a := .step step .zero
  obtain ⟨big,_,d,path,_,_⟩ := Bare.exact_prefix M pad first (by decide)
  intro halt
  have bad := (machine M).toTM.reachesIn_le_halt path .zero halt
  omega

theorem signed (l : x.length<P.w) (wide : P.D.w<P.w) {m : Meta P.D.toTM.Q}
    {a : Addr} {v : Ink} (fit : NativeFits P.w t m a) :
    inv P (guardAt P x) t m a v=true ↔
      m.state≠P.D.toTM.qhalt ∧ ¬(a=Slice.heads m ∨ enabled P.w x a) := by
  obtain ⟨_,_,read⟩ := Raw.render _ _ (by unfold width;omega) (minus_vars l wide)
  change Binary.observe ((minus P.D P.w x).compileRaw (width P.w))
    (query P.D P.w t m a v)=true ↔ _
  rw [read _ (Coast.Native.fixed ..)]
  exact minus_eval l wide m a v fit

theorem narrow (h : Head.room P) (l : x.length<P.w) (wide : P.D.w<P.w)
    (go : P.cfg.state≠P.D.toTM.qhalt) (r : W) :
    (¬clears P.D P.w P.d P.cfg P.state (guardAt P x) r) ↔ dropped P (banned P x) r := by
  change (¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P (guardAt P x)) r=true) ↔ _
  rw [testTrialBits,dropped]
  unfold Wide.names
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none => simp
  | some tr =>
    cases tr with
    | initial a =>
      have fit := Head.first_fits h (Stop.initialBound dec)
      have ok : (viewMeta P.cfg).state≠P.D.toTM.qhalt := go
      simp only [testTrial,Option.some.injEq,Trial.initial.injEq,exists_eq_left']
      by_cases b : distinctB a=true
      · rw [ite_eq_left b,signed (P:=P) l wide fit,and_iff_right ok,not_not,and_iff_right b]
        rfl
      simp [b]
    | closure t m a v =>
      have yes : testTrial P.D.toTM P.cfg P.d (inv P (guardAt P x)) (.closure t m a v)=true := by
        apply (Stop.transition ..).mpr
        intro _ prior
        have old := NativeJoin.heads_available prior
        have same : NativeJoin.heads m=Slice.heads m := by funext i;fin_cases i <;> rfl
        exact (((signed (P:=P) l wide (Early.oldFits dec).2).mp old).2 (.inl same)).elim
      exact iff_of_false (not_not.mpr yes) (by simp)
    | forbid t m a v =>
      have yes : testTrial P.D.toTM P.cfg P.d (inv P (guardAt P x)) (.forbid t m a v)=true := by
        simp only [testTrial]
        split
        · rename_i k
          have bound (n : ℕ) : Stop.clip P.w n<2^P.w :=
            (Stop.clipBound _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
          have addr : NativeFits P.w (Stop.clip P.w t) (Stop.project P.w m) a :=
            ⟨bound _,bound _,bound _,bound _,Stop.forbidBound dec⟩
          have same : inv P (guardAt P x) (Stop.clip P.w t) (Stop.project P.w m) a v =
              inv P (guardAt P x) t m a v := congrArg (Binary.observe _) (Stop.sameQuery ..)
          have no : inv P (guardAt P x) t m a v≠true :=
            fun u => ((signed (P:=P) l wide addr).mp (same.trans u)).1 k.2.1
          rw [Bool.eq_false_iff.mpr no];rfl
        rfl
      exact iff_of_false (not_not.mpr yes) (by simp)

theorem literal_failure (alive : M.qstart≠M.qhalt) (size : x.length<Shore.span M pad) (r : W) :
    let P := Select.packet M pad
    ¬demand (Shore.page M pad) (guardAt P x).encode r ↔ dropped P (banned P x) r :=
  (not_congr (Head.test_iff M pad _ r)).trans
    (narrow (P:=Select.packet M pad) (Select.space M pad) size (Select.codec M pad).fit
      (active alive pad) r)

end
end KnotRoundTrip.Next.Saturation.Mask
