import CutHot
import CutShield

/-! A single predicate serves every nonterminal obligation. Its
only possible error is an unreachable positive commit, strictly
later than the chosen genuine prefix. -/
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

variable {F : Verdict.Rule P.D.toTM}

open CoastlineQ.NativeJoin (meet prior_meet)
def ghost (P : Packet) (F : Verdict.Rule P.D.toTM) (j : ℕ) (r : Bits) :=
  ∃ t>j, ∃ m a v, decodeTrialBits P.w P.state r=some (.closure t m a v) ∧
    Stop.fires P t m a v ∧ m.state=F.hot ∧ m.outHead=1 ∧
    dangerB a (Staged.contents P m a v)=true ∧ m≠states P t

theorem weak {Q : Type} {A B : BoolInv 2 Q} (l : ∀ t m a v, A t m a v=true → B t m a v=true)
    {t : ℕ} {m : Meta Q} {a : Addr} {v : Old} (p : prior A t m a v=true) :
    prior B t m a v=true := by
  have f : meet A B=A := by
    funext t m a v;rw [meet]
    cases y : A t m a v
    · rfl
    rw [l _ _ _ _ y];rfl
  have z := prior_meet A B t m a v
  rw [f,p] at z
  exact (Bool.and_eq_true _ _).mp z.symm |>.2

variable {S : Finset Bits}
theorem implies (g : Shield P F j A) (h : Verdict.implements P F S)
    (old : prior A t m a v=true) : prior (reader P id S) t m a v=true :=
  weak (A:=A) (B:=reader P id S) (fun _ _ _ _ x => (h _ _ _ _).mpr
    (g.control _ _ _ _ x)) old

theorem continuation (p : Limited P B) (d : B+j<2^P.w)
    (g : Shield P F j A) (h : Verdict.implements P F S)
    (q : Negative P.D P.w P.d P.cfg)
    (s : decodeTrialBits P.w P.state r=some (.closure t m a v))
    (ok : Staged.active P t m a v) (old : prior A t m a v=true)
    (live : (Staged.after P m v).state≠P.D.toTM.qhalt) :
    A (t+1) (Staged.after P m v) a (Staged.contents P m a v)=true := by
  obtain ⟨_,_,cap⟩ := q.space
  apply g.accepts
  · have := ok.1;omega
  · exact Verdict.next h (implies g h old) (Verdict.width_out s) ok.2.2.1 live
  intro l
  have known := before s ok (fun b v f e => g.exact _ _ b v f e (by omega)) old
  have z := next p known ok.2.1
  exact ⟨fits p d l (Stop.closureBound s) z,z⟩

theorem exposure (p : Limited P B) (d : B+j<2^P.w) (codec : Stop.Codec P)
    (g : Shield P F j A) (h : Verdict.implements P F S)
    (hot : Author F) (init : Verdict.entry P F) (q : Negative P.D P.w P.d P.cfg)
    (l : r∈rows P)
    (bad : testTrialBits P.D.toTM P.cfg P.d P.w P.state (Stop.last P A) r≠true) :
    ghost P F j r := by
  unfold testTrialBits at bad
  cases s : decodeTrialBits (k:=2) P.w P.state r with
  | none => rw [s] at bad; exact (bad rfl).elim
  | some x =>
    rw [s] at bad
    cases x with
    | initial a =>
      exfalso;apply bad
      simp only [testTrial];split
      · next t =>
        rw [Stop.last]
        split
        · next z =>
          change (!dangerB a (Staged.initial P a))=true
          rw [Raw.start_safe q z a t];rfl
        have x : Known P 0 (viewMeta P.cfg) a (fun i => viewCell P.cfg (a i)) :=
          ⟨rfl,fun _ => rfl⟩
        exact g.accepts _ _ _ _ (Nat.two_pow_pos _)
          ⟨init.1,fun r => (init.2.1 r).elim,fun i u => congrArg (Nat.toBits _) (init.2.2 _ u)⟩
          (fun _ => ⟨fits p d (Nat.zero_le j) (Stop.initialBound s) x,x⟩)
      rfl
    | forbid t m a v =>
      exfalso;apply bad
      simp only [testTrial];split
      · next u => rw [Stop.last,ite_eq_left u.2.1,u.2.2.2];rfl
      rfl
    | closure t m a v =>
      have fail := mt (Stop.transition _ _ _ _ _ _).mpr bad
      push Not at fail
      obtain ⟨ok,old,miss⟩ := fail
      rw [Stop.old P A ok.2.1] at old
      have halt : (Staged.after P m v).state=P.D.toTM.qhalt := by
        by_contra e
        rw [Stop.last,ite_eq_right e] at miss
        exact miss (continuation p d g h q s ok old e)
      rw [Stop.last,ite_eq_left halt] at miss
      have danger : dangerB a (Staged.contents P m a v)=true := by simpa using miss
      have fire : Stop.fires P t m a v := ⟨⟨r,l,s⟩,ok,halt⟩
      obtain ⟨head,state,_⟩ := Verdict.fires h codec fire (implies g h old) danger
      have wrong : m≠states P t := by
        intro x
        rw [x] at state head
        exact not_here q hot _ state head
      have late : j<t := lt_of_not_ge (fun e =>
        wrong (before s ok (fun a v f m => g.exact _ _ a v f m e) old).1)
      exact ⟨t,late,m,a,v,s,fire,state,head,danger,wrong⟩

end
end KnotRoundTrip.Next.Shore.Cut
