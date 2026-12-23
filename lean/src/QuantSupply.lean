import QuantCauses
import QuantStagePrint
import QuantPaid

/-! With a common observable and an actual price bound, individual
explanations produce ONE native guard. The source table is selected
per machine and language. The positive support is selected per packet
and observable, before the choice of a suspect decoded row. -/
namespace CoastlineQ.Quant.Staged
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits width invariantOfCode)
open scoped Classical
noncomputable section
variable {α : Type} {P : Packet} {φ : Bits → α} {on : NativeJoin.Stage P.D.toTM.Q}
    {Z : BoolFormula} {N B : ℕ}

def issued (P : Packet) (φ : Bits → α) (on : NativeJoin.Stage P.D.toTM.Q) (N : ℕ) :=
  ∃ (C : RawCircuit) (s : Finset α), Native.within P.w N C ∧
    invariantOfCode (k:=2) P.D P.w C=protectedAt P φ on s ∧
    ∀ r∈rows P, Native.clears P.D P.w P.d P.cfg P.state C r

theorem compile [Fintype α] (cheap : Print.Affordable (width P.w) B φ)
    (flag : Print.StageFits P.D P.w on Z)
    (bill : Print.stageCharge (width P.w) B (Fintype.card α) Z.size≤N^3) :
    total P φ on ↔ issued P φ on N := by
  constructor
  · rintro ⟨s,all⟩
    obtain ⟨C,w,k,e⟩ := Print.emit_stage cheap flag (fun i => decide (i∈s))
    refine ⟨C,s,⟨w,k.trans bill⟩,e,fun r h => ?_⟩
    rw [Native.clears,e];exact all _ h
  · rintro ⟨C,s,_,e,h⟩
    refine ⟨s,fun r m => ?_⟩
    have u := h r m
    rw [Native.clears,e] at u
    exact u

theorem samples [Fintype α] (cheap : Print.Affordable (width P.w) B φ)
    (flag : Print.StageFits P.D P.w on Z)
    (bill : Print.stageCharge (width P.w) B (Fintype.card α) Z.size≤N^3) :
    issued P φ on N ↔ Horn.samples (passes P φ on) (rows P) (Fintype.card α+1) :=
  (compile cheap flag bill).symm.trans (helly P φ on)

theorem native (h : issued P φ on N) :
    Native.simultaneous P.D P.w P.d N P.cfg P.state := by
  obtain ⟨C,_,w,_,ok⟩ := h
  exact ⟨C,w,fun _ m => ok _ ((Native.words_iff _ _).mp m)⟩

theorem original {dom body : Language} {size : Bits → ℕ} {p : Bits}
    (link : Bridge.Link dom body size p P.D P.w P.d P.cfg P.state) (h : issued P φ on p.length) :
    ∃ C : RawCircuit, Native.within P.w p.length C ∧
      (∀ r : Bits, r.length=size p → pair (pair p C.encode) r∈body) ∧ Original dom size body p := by
  obtain ⟨C,_,u,_,out⟩ := h
  have good (r : Bits) (l : r.length=size p) :=
    (link.row _ u.2 r l).mpr (out _ (l.trans link.size))
  exact ⟨C,u,good,link.legal,C.encode,u.2,good⟩

/-- The two choices depend on different data. Neither includes
a list of the eventual rowwise valuations. -/
theorem joint [Fintype α] (cheap : Print.Affordable (width P.w) B φ)
    (flag : Print.StageFits P.D P.w on Z)
    (bill : Print.stageCharge (width P.w) B (Fintype.card α) Z.size≤N^3)
    (timing : Timing P on) :
    ∃ (S : Finset Bits) (low : Finset α),
      Horn.core (duty P φ on) (rows P) S low ∧ S.card≤Fintype.card α ∧
      ∀ L (T : QuantOrigin.Table P.D.toTM),
      Origin.reliable P.D.toTM L → QuantOrigin.Exact P.D.toTM L T →
      (issued P φ on N ↔ ∀ r∈rows P,
        ∃ s, Horn.obey (duty P φ on) S s ∧ explained P φ on T r s) := by
  obtain ⟨S,s,core,l,test⟩ := universal P φ on timing
  exact ⟨S,s,core,l,fun _ _ h u => (compile cheap flag bill).symm.trans (test _ _ h u)⟩

/-- No antecedent in this construction says that a full code or
a full upstream invariant already exists. Each valuation may change
even its replies on the fixed rows, provided their implications hold. -/
theorem supply [Fintype α] {L : Language} {T : QuantOrigin.Table P.D.toTM}
    {dom body : Language} {size : Bits → ℕ} {p : Bits}
    (link : Bridge.Link dom body size p P.D P.w P.d P.cfg P.state)
    (cheap : Print.Affordable (width P.w) B φ) (flag : Print.StageFits P.D P.w on Z)
    (bill : Print.stageCharge (width P.w) B (Fintype.card α) Z.size≤p.length^3)
    (timing : Timing P on) (reliable : Origin.reliable P.D.toTM L)
    (table : QuantOrigin.Exact P.D.toTM L T)
    (localProof : ∀ S : Finset Bits, (∀ r∈S, r∈rows P) → S.card≤Fintype.card α →
      ∀ r∈rows P, ∃ s, Horn.obey (duty P φ on) S s ∧ explained P φ on T r s) :
    ∃ C : RawCircuit, Native.within P.w p.length C ∧
      (∀ r : Bits, r.length=size p → pair (pair p C.encode) r∈body) ∧ Original dom size body p := by
  obtain ⟨S,a,k,l,t⟩ := joint cheap flag bill timing
  exact original link ((t _ _ reliable table).mpr (localProof S k.1.1 l))

/-- Conversely a NO packet forces one row, even when the solver
changes its valuation after learning the old reference rows. -/
theorem barrier [Fintype α] {L : Language} {T : QuantOrigin.Table P.D.toTM}
    {dom body : Language} {size : Bits → ℕ} {p : Bits}
    (link : Bridge.Link dom body size p P.D P.w P.d P.cfg P.state)
    (cheap : Print.Affordable (width P.w) B φ) (flag : Print.StageFits P.D P.w on Z)
    (bill : Print.stageCharge (width P.w) B (Fintype.card α) Z.size≤p.length^3)
    (timing : Timing P on) (rel : Origin.reliable P.D.toTM L)
    (tab : QuantOrigin.Exact P.D.toTM L T) (no : ¬Original dom size body p) :
    ∃ (S : Finset Bits) (s : Finset α),
      Horn.core (duty P φ on) (rows P) S s ∧ S.card≤Fintype.card α ∧
      ∃ r∈rows P, ∃ j m a v,
        Native.decodeTrialBits (k:=2) P.w P.state r=some (.closure j m a v) ∧
        unresolved P on T j m a v ∧
        ∀ u, Horn.obey (duty P φ on) S u → live P φ on u j m a v ∧ ¬passes P φ on r u := by
  obtain ⟨S,s,k,l,_⟩ := joint cheap flag bill timing
  refine ⟨S,s,k,l,common_failure timing rel tab k ?_⟩
  intro ok
  obtain ⟨_,_,_,q⟩ := original link ((compile cheap flag bill).mp ok)
  exact no q

theorem cost_bits {m : ℕ} (n : 1024≤N) (w : P.w=2*N+3)
    (room : 2^m+3≤Native.limit N) :
    Print.stageCharge (width P.w) 1 (2^m) BoolFormula.tru.size≤N^3 := by
  rw [w,show width (2*N+3)=14*N+27 by unfold width;omega]
  apply le_trans _ (Native.fee n).2
  apply Table.mono
  rw [show BoolFormula.tru.size=1 from rfl]
  have two : 0<(2:ℕ)^m := Nat.two_pow_pos _
  omega

end
end CoastlineQ.Quant.Staged
#print axioms CoastlineQ.Quant.Staged.joint
#print axioms CoastlineQ.Quant.Staged.supply
#print axioms CoastlineQ.Quant.Staged.barrier
#print axioms CoastlineQ.Quant.Staged.cost_bits
