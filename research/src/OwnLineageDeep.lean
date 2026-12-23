import OwnLineageVersion

/-! A chosen branch reaching INIT does not by itself authenticate the
other reads. For a full support deeper than the clock, the induction
below authenticates all of them. Determinism then identifies their
providers at the preceding time. -/
namespace CoastlineQ.Own.Lineage
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant Backward
open scoped Classical
noncomputable section

variable {P : Packet} {S : Set Bits} {n : Node P} {a : Addr} {t h B : ℕ}

private theorem project_id {Q : Type} {m : Meta Q} {w : ℕ} (l : metaAtMost B m)
    (u : B<2^w) : Stop.project w m=m := by
  obtain ⟨x,y,z⟩ := l
  rw [Stop.project,Stop.clip,Stop.clip,Stop.clip,Nat.fromBits_toBits (x.trans_lt u),
    Nat.fromBits_toBits (y.trans_lt u),Nat.fromBits_toBits (z.trans_lt u)]

theorem Kept.addresses {r : Row P} (k : Kept P S t h a r) (i : Fin 2 ⊕ Bool) :
    addressAtMost (2^P.w-1) (extendAddr r.ctrl a i) := by
  have fit := (Early.oldFits k.dec).1
  cases i with
  | inl j => exact fit.2.2.2.2 j
  | inr b =>
    cases b
    · exact Nat.le_sub_one_of_lt fit.2.2.1
    exact Nat.le_sub_one_of_lt fit.2.2.2.1

/-- This implication needs no assumption about layer zero, even
when it contains arbitrary words. The spare width is used only on
the actual configurations recovered by induction. -/
theorem deep (width : P.D.w<P.w)
    (space : ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d<2^P.w)
    (fit : NativeFits P.w t n.ctrl a) (s : n.key t a∈layer P S h) (extra : t<h) :
    ActualTraceInv P.D.toTM P.cfg t n.ctrl a n.values := by
  obtain ⟨B,init,room⟩ := space
  induction t generalizing h n a with
  | zero =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero extra.ne'
    have e := seed width (by omega) fit s
    rw [e.init]
    refine ⟨P.cfg,(probeExact_iff _ _ _ _).mpr .zero,?_,fun _ => rfl⟩
    exact project_id init (by omega)
  | succ t ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
    obtain ⟨r,row,next⟩ := peel width fit s
    obtain ⟨lt,live,dist,same⟩ := row.active
    have after : ActualTraceInv P.D.toTM P.cfg (t+1) (Staged.after P r.ctrl r.old) a
        (Staged.contents P r.ctrl a r.old) := by
      apply actualTraceAdvance (k:=2) P.D.toTM P.cfg P.d (by decide) t lt r.ctrl a r.old live
        ((distinctB_correct _).mp dist) ((consistentB_correct _ _).mp same)
      intro f mono inj
      let addr := fun i => extendAddr r.ctrl a (f i)
      let z : Node P := ⟨r.ctrl,fun i => r.old (f i)⟩
      have old := (Early.oldFits row.dec).1
      have ready : NativeFits P.w t z.ctrl addr :=
        ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,fun i => row.addresses (f i)⟩
      exact ih (n:=z) (a:=addr) (h:=k) ready
        ((see P _ _ _ _ _).mp (NativeJoin.prior_at row.support f mono inj)) (by omega)
    obtain ⟨u,p,fields,letters⟩ := after
    have small := probeExactRadius p init
    rw [←next]
    refine ⟨u,p,?_,letters⟩
    change Stop.project P.w (Staged.after P r.ctrl r.old)=viewMeta u
    rw [fields]
    exact project_id small (by omega)

/-- A fabricated root cannot have full depth. -/
theorem shallow (width : P.D.w<P.w)
    (space : ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d<2^P.w)
    (fit : NativeFits P.w t n.ctrl a) (s : n.key t a∈layer P S h)
    (bad : ¬ActualTraceInv P.D.toTM P.cfg t n.ctrl a n.values) : h≤t :=
  le_of_not_gt (fun extra => bad (deep width space fit s extra))

end
end CoastlineQ.Own.Lineage
#print axioms CoastlineQ.Own.Lineage.deep
#print axioms CoastlineQ.Own.Lineage.shallow
