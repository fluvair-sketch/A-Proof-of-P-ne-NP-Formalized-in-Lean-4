import CubeOneRead
import OriginMask
import FeedbackTruncate

/-! One genuine positive packet. Every choice of two writable head
addresses is a different semantic INIT observation. A single deletion
at time zero changes exactly this class of rows. No copy of the same
row is counted twice. -/
namespace KnotRoundTrip.Next.Saturation.Wide
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open scoped Classical
noncomputable section
variable {P : Packet} {C D : RawCircuit} {Q : P.D.toTM.Q → Prop} {x : Addr}

def before (P : Packet) (x : Addr) :=
  query P.D P.w 0 (viewMeta P.cfg) x (Staged.initial P x)
def names (P : Packet) (x : Addr) (r : W) :=
  decodeTrialBits (k:=2) P.w P.state r=some (.initial x)
def remove (P : Packet) (x : Addr) (C D : RawCircuit) :=
  ∀ t m a v, inv P D t m a v=true ↔ inv P C t m a v=true ∧
    query P.D P.w t m a v≠before P x

theorem buy (P : Packet) (wf : C.WellFormed (width P.w)) (x : Addr) :
    ∃ D, D.WellFormed (width P.w) ∧ D.length≤C.length+6*width P.w+7 ∧ remove P x C D := by
  have size : ∀ i∈({before P x} : Finset W), i.length=width P.w := by
    intro i h
    rw [Finset.mem_singleton.mp h];exact fixed ..
  obtain ⟨D,ok,cost,read⟩ := Origin.build (by unfold width;omega) wf size
  refine ⟨D,ok,?_,fun t m a v => ?_⟩
  · simp only [Origin.widthCost,Finset.card_singleton,mul_one] at cost
    omega
  have eq := read _ (fixed (raw:=P.D) (w:=P.w) (t:=t) m a v)
  simp only [Origin.remove,Set.mem_ofPred_eq,Finset.mem_singleton] at eq
  exact eq

theorem initial_at (room : Head.room P) (wide : P.D.w<P.w)
    (ctrl : Bare.Protection P Q) (old : Bare.Controls P Q C)
    (edit : remove P x C D) (inj : distinctB x=true)
    (limit : ∀ i, addressAtMost (2^P.w-1) (x i))
    {a : Addr} (small : ∀ i, addressAtMost (2^P.w-1) (a i)) :
    testTrial P.D.toTM P.cfg P.d (inv P D) (.initial a)=true ↔ a≠x := by
  simp only [testTrial]
  split
  · have ok : inv P C 0 (viewMeta P.cfg) a (Staged.initial P a)=true :=
      (Bare.unclip old _ _ _ _ small).mpr ctrl.init
    change inv P D 0 (viewMeta P.cfg) a (Staged.initial P a)=true ↔ _
    rw [edit,and_iff_right ok]
    exact ⟨fun ne eq => ne (by subst a;rfl),fun diff eq =>
      diff (Coast.Native.injective wide (Head.first_fits room small)
        (Head.first_fits room limit) eq).2.2.1⟩
  rename_i clash
  exact iff_of_true rfl (fun e => clash (e.symm ▸ inj))

theorem later (room : Head.room P) (ctrl : Bare.Protection P Q)
    (old : Bare.Controls P Q C) (edit : remove P x C D)
    {t : ℕ} {m : Meta P.D.toTM.Q} {a : Addr} {v : NativeJoin.Old} {r : W}
    (d : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v)) :
    testTrial P.D.toTM P.cfg P.d (inv P D) (.closure t m a v)=true := by
  apply (Stop.transition ..).mpr
  intro act prior
  have prev := NativeJoin.prior_at prior Sum.inl (fun _ _ e => e)
    ((distinctB_correct _).mp act.2.2.1)
  have reads := (edit _ _ _ _).mp prev
  have live := (Bare.unclip old _ _ _ _ (Stop.closureBound d)).mp reads.1
  apply (edit _ _ _ _).mpr
  refine ⟨(Bare.unclip old _ _ _ _ (Stop.closureBound d)).mpr
    (ctrl.step _ _ _ _ live),?_⟩
  intro e
  obtain ⟨b,_,big⟩ := room
  have k : t+1<2^P.w := lt_of_le_of_lt act.1 (lt_of_le_of_lt (Nat.le_add_left _ b) big)
  have arg := congrArg (fun z : W => Nat.fromBits (z.take P.w)) e
  rw [before,Feedback.Slice.stamp _ _ _ k,Feedback.Slice.stamp _ _ _ (Nat.two_pow_pos _)] at arg
  omega

theorem detects (room : Head.room P) (wide : P.D.w<P.w)
    (ctrl : Bare.Protection P Q) (old : Bare.Controls P Q C) (edit : remove P x C D)
    (inj : distinctB x=true) (limit : ∀ i, addressAtMost (2^P.w-1) (x i)) (r : W) :
    (¬clears P.D P.w P.d P.cfg P.state D r) ↔ names P x r := by
  change (¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P D) r=true) ↔ _
  rw [testTrialBits,names]
  cases d : decodeTrialBits (k:=2) P.w P.state r with
  | none => simp
  | some k =>
    cases k with
    | initial a =>
      simp only [Option.some.injEq,Trial.initial.injEq]
      exact (not_congr (initial_at room wide ctrl old edit inj limit (Stop.initialBound d))).trans not_not
    | closure t m a v =>
      exact iff_of_false (not_not.mpr (later room ctrl old edit d)) (by simp)
    | forbid t m a v =>
      have yes : testTrial P.D.toTM P.cfg P.d (inv P D) (.forbid t m a v)=true := by
        simp only [testTrial]
        split
        · rename_i active
          have ne : inv P D t m a v≠true := fun hit => ctrl.no (active.2.1 ▸
            (Bare.unclip old _ _ _ _ (Stop.forbidBound d)).mp ((edit _ _ _ _).mp hit).1)
          rw [Bool.eq_false_iff.mpr ne];rfl
        rfl
      exact iff_of_false (not_not.mpr yes) (by simp)

end
end KnotRoundTrip.Next.Saturation.Wide
