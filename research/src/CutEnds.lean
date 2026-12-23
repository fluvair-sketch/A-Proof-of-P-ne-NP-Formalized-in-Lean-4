import CutOriginal
import ConeAccept

/-! Separate INIT and genuine FORBID obligations. No malformed
row, alias or vacuous guard can supply either of the two. -/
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

open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc uniformCompactDomain_own)
open Verdict (pack rule)
variable {D : TM k} {pad : ℕ} {S : Finset Bits}

def start (P : Packet) (r : Bits) :=
  ∃ a : Addr, decodeTrialBits P.w P.state r=some (.initial a) ∧ distinctB a=true
def finish (P : Packet) (H : ℕ) (r : Bits) :=
  ∃ t>H, ∃ m a v, decodeTrialBits (k:=2) P.w P.state r=some (.forbid t m a v) ∧
    t≤P.d ∧ m.state=P.D.toTM.qhalt ∧ distinctB a=true ∧ dangerB a v=true

theorem beginning (P : Packet) (q : ¬clears P.D P.w P.d P.cfg P.state Cone.black r) : start P r := by
  unfold clears testTrialBits at q
  cases d : decodeTrialBits (k:=2) P.w P.state r with
  | none => rw [d] at q; exact (q rfl).elim
  | some x =>
    rw [d] at q
    cases x with
    | initial a =>
      refine ⟨a,d,Classical.byContradiction ?_⟩
      intro t
      exact q (by simp [testTrial,t])
    | closure j m a v =>
      apply False.elim
      apply q
      refine (Stop.transition _ _ _ _ _ _).mpr ?_
      intro k h
      have g := prior_at h Sum.inl (fun _ _ u => u) ((distinctB_correct _).mp k.2.2.1)
      have e : false=true := g
      contradiction
    | forbid =>
      apply False.elim
      apply q
      simp only [testTrial];split <;> rfl

structure Free (P : Packet) (H : ℕ) (A : BoolInv 2 P.D.toTM.Q) : Prop where
  valid : ∀ t m a v, NativeFits P.w t m a →
    (A t m a v=true ↔ (t≤H → Known P t m a v))
  later : ∀ t m a v, H<t → t<2^P.w → A t m a v=true

theorem terminal (p : Limited P B) (cap : B+H<2^P.w) (n : Negative P.D P.w P.d P.cfg)
    (f : Free P H A) (bad : testTrialBits P.D.toTM P.cfg P.d P.w P.state A r≠true) :
    finish P H r := by
  unfold testTrialBits at bad
  cases s : decodeTrialBits (k:=2) P.w P.state r with
  | none => rw [s] at bad;exact (bad rfl).elim
  | some x =>
    rw [s] at bad
    cases x with
    | initial a =>
      exfalso;apply bad
      simp only [testTrial];split
      · have ok : Known P 0 (viewMeta P.cfg) a (fun i => viewCell P.cfg (a i)) :=
          ⟨rfl,fun _ => rfl⟩
        exact (f.valid _ _ _ _ (fits p cap (Nat.zero_le H) (Stop.initialBound s) ok)).mpr (fun _ => ok)
      rfl
    | closure t m a v =>
      exfalso;apply bad
      apply (Stop.transition _ _ _ _ _ _).mpr
      intro act old
      by_cases k : t+1≤H
      · have follow := before s act
          (fun a v r q => (f.valid _ _ _ _ r).mp q (by omega)) old
        have e := next p follow act.2.1
        exact (f.valid _ _ _ _ (fits p cap k (Stop.closureBound s) e)).mpr (fun _ => e)
      obtain ⟨_,_,d⟩ := n.space
      exact f.later _ _ _ _ (lt_of_not_ge k) (by have := act.1;omega)
    | forbid t m a v =>
      by_cases h : t≤P.d ∧ m.state=P.D.toTM.qhalt ∧ distinctB a=true ∧ dangerB a v=true
      · refine ⟨t,lt_of_not_ge ?_,m,a,v,s,h⟩
        intro e
        have u : A t m a v=true := by simpa [testTrial,h] using bad
        have y := (f.valid _ _ _ _ (Clip.valid s)).mp u e
        exact Bool.false_ne_true ((no_danger n y h.2.1).symm.trans h.2.2.2)
      exact False.elim (bad (by simp [testTrial,h]))

end
end KnotRoundTrip.Next.Shore.Cut
