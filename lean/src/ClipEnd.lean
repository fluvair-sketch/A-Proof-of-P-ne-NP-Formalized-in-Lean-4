import QuantEarlyBudget
import ShoreSelf

/-! Closing a trace-based invariant exactly when a true halt has
been reached. The prefix guard by itself is permissive afterwards.
Conjoin one paid comparison with the terminal time. -/
namespace KnotRoundTrip.Next.Shore.Clip
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (Old Loc prior prior_at)
open scoped Classical
noncomputable section
variable {P : Packet} {H t j n : ℕ} {U : Finset Writable}
  {ctrl : ℕ → Meta P.D.toTM.Q} {ink : ℕ → Writable → Γ}
  {A : BoolInv 2 P.D.toTM.Q} {m : Meta P.D.toTM.Q} {a : Addr}
  {v : Old} {r : Bits}

theorem track (s : Segment P H U ctrl ink) {c f : Cfg 1 P.D.toTM.Q}
    (p : P.D.toTM.reachesIn n c f) (e : j+n=H)
    (q : ctrl j=viewMeta c) (w : ink j=viewCell c) (u : c.input.cells=P.cfg.input.cells) :
    ctrl H=viewMeta f := by
  induction p generalizing j with
  | zero => rw [←e,Nat.add_zero]; exact q
  | @step c y n f d _ ih =>
    obtain ⟨i,g,z⟩ := exactLocalStep d u
    have h : (ctrl j).state≠P.D.toTM.qhalt := by rw [q];exact P.D.toTM.state_ne_qhalt_of_step d
    obtain ⟨a,b⟩ := s.step j (by omega) h
    rw [q,w] at a
    simp only [q,w] at b
    exact ih (j:=j+1) (by omega) (a.trans g.symm) (funext fun x => (b x).trans (z x).symm) i

theorem halted (s : Segment P H U ctrl ink) {f : Cfg 1 P.D.toTM.Q}
    (p : P.D.toTM.reachesIn H P.cfg f) (h : P.D.toTM.halted f) :
    (ctrl H).state=P.D.toTM.qhalt := by
  rw [track s p (Nat.zero_add H) s.init s.content rfl]
  exact h

def Closed (P : Packet) (H : ℕ) (U : Finset Writable)
    (ctrl : ℕ → Meta P.D.toTM.Q) (ink : ℕ → Writable → Γ) (A : BoolInv 2 P.D.toTM.Q) :=
  ∀ t m a v, NativeFits P.w t m a →
    (A t m a v=true ↔ t≤H ∧ Matches H U ctrl ink t m a v)
def relax {Q : Type} (H : ℕ) (A : BoolInv 2 Q) : BoolInv 2 Q :=
  fun t m a v => if t≤H then A t m a v else true

theorem advance (s : Segment P H U ctrl ink) (stop : (ctrl H).state=P.D.toTM.qhalt)
    (read : Closed P H U ctrl ink A)
    (d : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v))
    (go : m.state≠P.D.toTM.qhalt) (old : prior A t m a v=true) (inj : distinctB a=true) :
    A (t+1) (Staged.after P m v) a (Staged.contents P m a v)=true := by
  have tgt : A t m a (fun i => v (.inl i))=true :=
    prior_at old Sum.inl (fun _ _ z => z) ((distinctB_correct _).mp inj)
  obtain ⟨time,iv⟩ := (read _ _ _ _ (Early.oldFits (P:=P) d).1).mp tgt
  have early : t<H := lt_of_le_of_ne time (by
    intro y;exact go (by rw [(iv time).1,y,stop]))
  have view : Reads P H U ctrl ink (relax H A) := by
    intro n m a v fit
    by_cases l : n≤H
    · rw [relax,ite_eq_left l,read _ _ _ _ fit,and_iff_right l]
    rw [relax,ite_eq_right l];exact iff_of_true rfl (fun h => (l h).elim)
  have prev : prior (relax H A) t m a v=true := by
    simpa only [prior,relax,ite_eq_left time] using old
  have ok := (Early.safe_step s view d go prev inj early).1
  rwa [relax,ite_eq_left (show t+1≤H from early)] at ok

end
end KnotRoundTrip.Next.Shore.Clip
