import QuantStaged
import QuantOrigin

/-! A separate local explanation can discharge each decoded risk.
They need not agree with each other. Only a fixed short family of
upstream implications, chosen before the explanations, is shared.
On failure there is one fixed KEEP which defeats every explanation
that passes the upstream family. -/
namespace CoastlineQ.Quant.Staged
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open NativeJoin (prior late late_iff Stage safePair Loc Old)
open scoped Classical
noncomputable section
variable {α : Type} (P : Packet) (φ : Bits → α) (on : Stage P.D.toTM.Q)

structure Timing : Prop where
  beginOk : ∀ a : Loc, distinctB a=true → on 0 (viewMeta P.cfg)=true →
    safePair a (initial P a)=true
  endOn : ∀ t≤P.d, ∀ m : Meta P.D.toTM.Q, m.state=P.D.toTM.qhalt → on t m=true

def key (m : Meta P.D.toTM.Q) (v : Old) : QuantOrigin.Key P.D.toTM :=
  (m.state,P.cfg.input.cells m.inputHead,v (.inr false),v (.inr true))

/-- Only a genuine write into one of the two tracked cells is
required to have an origin. A change to an unrelated output is
not a failed native conclusion of this row. -/
def unresolved (T : QuantOrigin.Table P.D.toTM) (j : ℕ) (m : Meta P.D.toTM.Q)
    (a : Loc) (v : Old) :=
  Feedback.carried P.D.toTM on j m a v ∨
    ((∃ i, a i = .out m.outHead) ∧ Feedback.writesOne P.D.toTM P.cfg m v ∧
      ¬QuantOrigin.hit T (key P m v))

def live (s : Finset α) (j : ℕ) (m : Meta P.D.toTM.Q) (a : Loc) (v : Old) :=
  Feedback.permitted P.D.toTM P.cfg P.d (reader P φ s) on j m a v

def explained (T : QuantOrigin.Table P.D.toTM) (r : Bits) (s : Finset α) :=
  ∀ j m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure j m a v) →
    live P φ on s j m a v → ¬unresolved P on T j m a v

variable {P φ on} {s u : Finset α} {j : ℕ} {m : Meta P.D.toTM.Q} {a : Loc} {v : Old}
    {r : Bits} {T : QuantOrigin.Table P.D.toTM} {L : Language}

theorem larger_live (l : s⊆u) (h : live P φ on s j m a v) : live P φ on u j m a v :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,past P φ on l h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem reject (conflict : unresolved P on T j m a v)
    (old : live P φ on s j m a v) :
    ¬checkAt P φ on s (.closure j m a v) := by
  apply NativeJoin.breaks
  obtain ⟨lt,go,inj,cons,prev,act⟩ := old
  refine ⟨lt,go,inj,cons,prev,NativeJoin.heads_available prev,act,?_⟩
  rcases conflict with ⟨off,i,h,slot,nw,one⟩|⟨⟨i,slot⟩,⟨pos,one⟩,_⟩
  · exact ⟨i,h,slot,Or.inr ⟨nw,off,one⟩⟩
  · exact ⟨i,_,slot,Or.inl ⟨pos,rfl,one⟩⟩

theorem covered (h : passes P φ on r s) (T : QuantOrigin.Table P.D.toTM) :
    explained P φ on T r s := by
  intro j m a v dec prev conf
  unfold passes testTrialBits at h
  rw [dec] at h
  exact reject conf prev h

theorem locate (timing : Timing P on) (reliable : Origin.reliable P.D.toTM L)
    (table : QuantOrigin.Exact P.D.toTM L T)
    (head : duty P φ on r s) (fail : ¬passes P φ on r s) :
    ∃ j m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure j m a v) ∧
      live P φ on s j m a v ∧ unresolved P on T j m a v := by
  unfold passes testTrialBits at fail
  unfold duty at head
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none => rw [dec] at fail;exact (fail rfl).elim
  | some z =>
    rw [dec] at fail head
    cases z with
    | initial a =>
      exact (fail ((seed P φ on s a).mpr fun valid =>
        (late_iff _ _ _ _ _ _).mpr ⟨head valid,timing.beginOk _ valid⟩)).elim
    | forbid t m a v =>
      apply False.elim
      apply fail
      apply (ban _ _ _ _ _ _ _ _).mpr
      rintro ⟨lt,stop,_,danger⟩ ok
      have g := ((late_iff _ _ _ _ _ _).mp ok).2 (timing.endOn t lt m stop)
      obtain ⟨i,slot,one⟩ := (dangerB_correct _ _).mp danger
      exact (NativeJoin.pair_iff _ _).mp g i 1 slot one
    | closure j m a v =>
      have bad := mt (keep P φ on s j m a v).mpr fail
      push Not at bad
      obtain ⟨valid,prev,no⟩ := bad
      have lost : ¬(on (j+1) (after P m v)=true →
          safePair a (contents P m a v)=true) :=
        fun ok => no ((late_iff _ _ _ _ _ _).mpr ⟨head valid prev,ok⟩)
      rw [NativeJoin.pair_iff] at lost
      push Not at lost
      obtain ⟨act,i,h,slot,one⟩ := lost
      obtain ⟨lt,go,inj,cons⟩ := valid
      have inject := (distinctB_correct _).mp inj
      refine ⟨j,m,a,v,rfl,⟨lt,go,inject,(consistentB_correct _ _).mp cons,prev,act⟩,?_⟩
      unfold contents at one
      rw [slot,nextCell] at one
      split at one
      · rename_i w
        refine Or.inr ⟨⟨i,by rw [slot,w.2]⟩,⟨w.1,one⟩,fun hit => ?_⟩
        have e := (QuantOrigin.represents_iff table go (P.cfg.input.cells m.inputHead)
          (v (.inr false)) (v (.inr true))).mpr hit
        exact Origin.excludes reliable go e one
      · rename_i miss
        have off : on j m=false := by
          apply Bool.eq_false_iff.mpr
          intro earlier
          have goal : protectedAt P φ on s j m a (fun i => v (.inl i))=true :=
            NativeJoin.prior_at prev Sum.inl (fun _ _ h => h) inject
          exact (NativeJoin.pair_iff _ _).mp
            (((late_iff _ _ _ _ _ _).mp goal).2 earlier) i h slot one
        exact Or.inl ⟨off,i,h,slot,miss,one⟩

theorem universal [Fintype α] (P : Packet) (φ : Bits → α) (on : Stage P.D.toTM.Q)
    (timing : Timing P on) :
    ∃ (S : Finset Bits) (low : Finset α),
      Horn.core (duty P φ on) (rows P) S low ∧ S.card≤Fintype.card α ∧
      ∀ L (T : QuantOrigin.Table P.D.toTM),
      Origin.reliable P.D.toTM L → QuantOrigin.Exact P.D.toTM L T →
      (total P φ on ↔ ∀ r∈rows P, ∃ s,
        Horn.obey (duty P φ on) S s ∧ explained P φ on T r s) := by
  obtain ⟨S,b,k,l,_⟩ := exchange P φ on
  refine ⟨S,b,k,l,fun L T rel tab => ?_⟩
  constructor
  · rintro ⟨u,pass⟩ r hr
    exact ⟨u,fun _ e => paid_head _ _ _ (pass _ (k.1.1 _ e)),covered (pass r hr) T⟩
  · intro rowwise
    refine ⟨b,fun r hr => ?_⟩
    by_contra fail
    obtain ⟨j,m,a,v,dec,old,miss⟩ := locate timing rel tab (k.2 r hr) fail
    obtain ⟨u,h,g⟩ := rowwise r hr
    exact g _ _ _ _ dec (larger_live (k.1.2.2 _ h) old) miss

/-- The swapped negative quantifiers. A single decoded row with one
fixed old array defeats every valuation passing S. It does not depend
on the program's attempt to change the location of its failure. -/
theorem common_failure (timing : Timing P on) (rel : Origin.reliable P.D.toTM L)
    (tab : QuantOrigin.Exact P.D.toTM L T)
    {S : Finset Bits} (k : Horn.core (duty P φ on) (rows P) S s)
    (no : ¬total P φ on) :
    ∃ r∈rows P, ∃ j m a v,
      decodeTrialBits (k:=2) P.w P.state r=some (.closure j m a v) ∧ unresolved P on T j m a v ∧
      ∀ u, Horn.obey (duty P φ on) S u →
        live P φ on u j m a v ∧ ¬passes P φ on r u := by
  have miss : ¬∀ r∈rows P, passes P φ on r s := fun x => no ⟨s,x⟩
  push Not at miss
  obtain ⟨r,l,f⟩ := miss
  obtain ⟨j,m,a,v,d,h,e⟩ := locate timing rel tab (k.2 _ l) f
  refine ⟨r,l,j,m,a,v,d,e,fun u met => ?_⟩
  have active := larger_live (k.1.2.2 _ met) h
  exact ⟨active,fun ok => covered ok T _ _ _ _ d active e⟩

end
end CoastlineQ.Quant.Staged
#print axioms CoastlineQ.Quant.Staged.universal
#print axioms CoastlineQ.Quant.Staged.common_failure
