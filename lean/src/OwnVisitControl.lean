import OwnTruth

/-! A cut in the native transition table.  The flag refers only to
a region of existing control states.  It switches on at the step
leaving readHi and stays on until halt. -/
namespace CoastlineQ.Own.Visit
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section

variable {M B : TM 1} {Z : Zones B}

structure Cut (M : TM 1) (Z : Zones M) where
  seen : M.Q → Prop
  final : seen M.qhalt
  prior : ¬seen Z.readHi
  move : ∀ q i w o, Z.valid q → q≠M.qhalt →
    (seen (M.δ q i (fun _ => w) o).1 ↔ seen q ∨ q=Z.readHi)

namespace Cut

def lift (L : Control.Lift B M) (C : Cut B Z)
    (outside : ∀ q i w o, L.extra q → ∀ r, L.f r=(M.δ q i (fun _ => w) o).1 → ¬C.seen r) :
    Cut M (L.push Z) where
  seen x := ∃ r, L.f r=x ∧ C.seen r
  final := ⟨_,L.halt,C.final⟩
  prior := fun h => C.prior (L.pull h)
  move := by
    intro q i w o v live
    rcases v with h|⟨p,rfl,u⟩
    · refine iff_of_false ?_ ?_
      · rintro ⟨r,e,t⟩
        exact outside q i w o h r e t
      rintro (⟨r,e,_⟩|e)
      · exact L.apart h r e.symm
      exact L.apart h _ e
    have a : p≠B.qhalt := fun e => live ((congrArg L.f e).trans L.halt)
    rw [L.row p i w o a]
    have m := C.move p i w o u a
    constructor
    · intro t
      rcases m.mp (L.pull t) with s|e
      · exact Or.inl ⟨_,rfl,s⟩
      exact Or.inr (congrArg L.f e)
    rintro (s|e)
    · exact ⟨_,rfl,m.mpr (Or.inl (L.pull s))⟩
    exact ⟨_,rfl,m.mpr (Or.inr (L.inj e))⟩

def ordinary (A : TM 1) (C : Cut B Z) (h : ¬C.seen B.qstart) :
    Cut (seqTM A B) ((Control.ordinary A B).push Z) := by
  apply lift (Control.ordinary A B) C
  rintro _ i w o ⟨q,rfl⟩ r e
  simp only [seqTM] at e
  split at e
  · rw [Sum.inr.inj e]
    exact h
  exact (Sum.inr_ne_inl e).elim

def fused (A : TM 1) (C : Cut B Z)
    (h : ∀ i w o, ¬C.seen (B.δ B.qstart i (fun _ => w) o).1) :
    Cut (fusedSeqTM A B) ((Control.fused A B).push Z) := by
  apply lift (Control.fused A B) C
  rintro _ i w o ⟨q,rfl⟩ r e
  simp only [fusedSeqTM] at e
  split at e
  · rw [Sum.inr.inj e]
    exact h i w o
  exact (Sum.inr_ne_inl e).elim

end Cut

def verdict (j : ℕ) : Cut (writePackedVerdictTM j) (Control.verdict j) where
  seen q := 2≤q.1.val
  final := by change 2≤(5 : ℕ); decide
  prior := by change ¬2≤(1 : ℕ); decide
  move := by
    intro q i w o v live
    change Control.Canonical j q at v
    cases v with
    | count r =>
      by_cases hr : r.val=0
      · have hz : r=0 := Fin.ext hr
        subst r
        simp [Control.verdict,writePackedVerdictTM]
      have hz : r≠0 := fun e => hr (congrArg Fin.val e)
      simp [Control.verdict,writePackedVerdictTM,hr,hz]
    | rewind b =>
      by_cases h : o=Γ.start <;> simp [Control.verdict,writePackedVerdictTM,h]
    | done => exact False.elim (live rfl)
    | _ => simp [Control.verdict,writePackedVerdictTM]

variable {j : ℕ} (A : TM j)

def decision : Cut (packetDecisionTM A) (Control.decision A) :=
  Cut.ordinary (packedPacketReplayTM A) (verdict j) (by change ¬2≤(0 : ℕ); decide)

theorem decision_before (i w o : Γ) :
    ¬(decision A).seen ((packetDecisionTM A).δ (packetDecisionTM A).qstart i (fun _ => w) o).1 := by
  have s : Entry (Control.decision A) (packetDecisionTM A).qstart :=
    (Control.ordinary _ _).outside (Control.verdict j) ⟨_,rfl⟩
  rw [(decision A).move _ i w o s.1 s.2.2.2.2]
  rintro (⟨_,e,_⟩|e)
  · exact Sum.inr_ne_inl e
  exact Sum.inl_ne_inr e

def tail : Cut (fusedSeqTM cleanupReplayTM (packetDecisionTM A)) (Control.tail A) :=
  Cut.fused cleanupReplayTM (decision A) (decision_before A)

def native : Cut (nativePackedCompilerTM A) (Control.native A) :=
  Cut.ordinary nativePacketPrepTM (tail A) (by rintro ⟨_,e,_⟩; exact Sum.inr_ne_inl e)

def cut : Cut (machine A).toTM (zones A) :=
  Cut.lift (Control.dense (nativePackedCompilerTM A)) (native A) (fun _ _ _ _ h => h.elim)

theorem before (x : Qualified A) : ¬(cut A).seen (packet A x).cfg.state := by
  intro s
  have u : (native A).seen (nativeCompilerCheckpoint A (machine A)
      (KnotRoundTrip.Next.Shore.suffix x.val)).state :=
    (Control.dense (nativePackedCompilerTM A)).pull s
  obtain ⟨_,e,_⟩ := u
  exact Sum.inr_ne_inl e

end
end CoastlineQ.Own.Visit
#print axioms CoastlineQ.Own.Visit.cut
#print axioms CoastlineQ.Own.Visit.before
