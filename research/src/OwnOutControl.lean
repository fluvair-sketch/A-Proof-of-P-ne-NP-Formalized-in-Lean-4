import OwnOutControlSim

/-! Compose the output-preservation rule from the actual preparation
checkpoint to every nonterminal successor of the decoded compiler.
Only the final transition into the whole-machine halt is exempt. -/
namespace CoastlineQ.Own.OutControl
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open scoped Classical
noncomputable section

variable {M B : TM 1}

def ordinary (F : Colors M) (G : Colors B) : Colors (seqTM M B) where
  ok := Sum.elim F.ok G.ok
  seen := Sum.elim F.seen G.seen

def fused (F : Colors M) (G : Colors B) : Colors (fusedSeqTM M B) where
  ok := Sum.elim F.ok G.ok
  seen := Sum.elim F.seen G.seen

theorem ordinary_ok {F : Colors M} {G : Colors B} (l : Strong M F) (r : Law B G)
    (start : G.ok B.qstart) (openAt : ∀ s, G.seen B.qstart s) :
    Law (seqTM M B) (ordinary F G) := by
  intro q i w o live ok read
  dsimp only
  intro next
  cases q with
  | inl q =>
    by_cases e : q=M.qhalt
    · simp only [seqTM,ite_eq_left e]
      exact ⟨start,keep o,fun y _ => openAt y⟩
    simp only [seqTM,ite_eq_right e]
    exact l q i w o e ok read
  | inr q =>
    have go : q≠B.qhalt := fun e => live (congrArg Sum.inr e)
    simp only [seqTM,ite_eq_right go] at next ⊢
    exact r q i w o go ok read (fun e => next (congrArg Sum.inr e))

theorem fused_ok {F : Colors M} {G : Colors B} (l : Strong M F) (r : Law B G)
    (start : G.ok B.qstart) (openAt : ∀ s, G.seen B.qstart s) (active : B.qstart≠B.qhalt) :
    Law (fusedSeqTM M B) (fused F G) := by
  intro q i w o live ok read
  dsimp only
  intro next
  cases q with
  | inl q =>
    by_cases e : q=M.qhalt
    · simp only [fusedSeqTM,ite_eq_left e] at next ⊢
      exact r B.qstart i w o active start (openAt o) (fun u => next (congrArg Sum.inr u))
    simp only [fusedSeqTM,ite_eq_right e]
    exact l q i w o e ok read
  | inr q =>
    exact r q i w o (fun u => live (congrArg Sum.inr u)) ok read
      (fun u => next (congrArg Sum.inr u))

def plain (M : TM 1) : Colors M := ⟨fun _ => True,fun _ _ => True⟩

/-- The prefix before this checkpoint is allowed to construct the
packet. On the left side of the outer splice we keep only its exit. -/
def prep : Colors nativePacketPrepTM :=
  ⟨fun q => q=nativePacketPrepTM.qhalt,fun _ _ => True⟩

theorem prep_ok : Strong nativePacketPrepTM prep :=
  fun _ _ _ _ live h _ => (live h).elim

theorem clean_ok : Strong cleanupReplayTM (plain cleanupReplayTM) := by
  intro q i w o live _ _
  cases q with
  | inl q =>
    simp only [Step,cleanupReplayTM,seqTM]
    split <;> exact ⟨trivial,keep o,fun _ _ => trivial⟩
  | inr q =>
    have go : q≠parkShortReplayTM.qhalt := fun e => live (congrArg Sum.inr e)
    simp only [Step,cleanupReplayTM,seqTM,ite_eq_right go]
    exact ⟨trivial,keep o,fun _ _ => trivial⟩

theorem writer_ok (j : ℕ) : Law (writePackedVerdictTM j) (plain (writePackedVerdictTM j)) := by
  rintro ⟨p,r,a,b⟩ i w o _ _ _
  simp only [writePackedVerdictTM]
  split
  · exact fun _ => ⟨trivial,keep o,fun _ _ => trivial⟩
  split
  · split <;> exact fun _ => ⟨trivial,keep o,fun _ _ => trivial⟩
  split
  · exact fun _ => ⟨trivial,keep o,fun _ _ => trivial⟩
  split
  · exact fun _ => ⟨trivial,keep o,fun _ _ => trivial⟩
  exact fun e => (e rfl).elim

def dense (F : Colors M) : Colors M.descOfTM.toTM where
  ok s := ∃ q, Control.code M q=s ∧ F.ok q
  seen s y := ∃ q, Control.code M q=s ∧ F.seen q y

theorem dense_ok {F : Colors M} (h : Law M F) : Law M.descOfTM.toTM (dense F) := by
  rintro _ i w o live ⟨q,rfl,ok⟩ ⟨p,e,seen⟩
  dsimp only
  intro next
  have same : p=q := (Control.dense M).inj e
  subst p
  have go : q≠M.qhalt := fun u =>
    live ((congrArg (Control.code M) u).trans (Control.dense M).halt)
  rw [Control.query] at next ⊢
  obtain ⟨u,v,x⟩ := h q i w o go ok seen
    (fun z => next ((congrArg (Control.code M) z).trans (Control.dense M).halt))
  exact ⟨⟨_,rfl,u⟩,v,fun y m => ⟨_,rfl,x y m⟩⟩

variable {j : ℕ} (A : TM j)

def decision : Colors (packetDecisionTM A) :=
  ordinary (replay A) (plain (writePackedVerdictTM j))
def tail : Colors (fusedSeqTM cleanupReplayTM (packetDecisionTM A)) :=
  fused (plain cleanupReplayTM) (decision A)
def native : Colors (nativePackedCompilerTM A) := ordinary prep (tail A)
def colors : Colors (machine A).toTM := dense (native A)

theorem decision_ok : Law (packetDecisionTM A) (decision A) :=
  ordinary_ok (replay_ok A) (writer_ok j) trivial (fun _ => trivial)

theorem tail_ok : Law (fusedSeqTM cleanupReplayTM (packetDecisionTM A)) (tail A) :=
  fused_ok clean_ok (decision_ok A) trivial (fun _ => trivial) Sum.inl_ne_inr

theorem native_ok : Law (nativePackedCompilerTM A) (native A) :=
  ordinary_ok prep_ok (tail_ok A) trivial (fun _ => trivial)

theorem law : Law (machine A).toTM (colors A) := dense_ok (native_ok A)

theorem init (pad : ℕ) :
    let q := (rawCompilerCheckpoint A (Shore.suffix pad)).state
    (colors A).ok q ∧ ∀ o, (colors A).seen q o := by
  let s := (nativeCompilerCheckpoint A (machine A) (Shore.suffix pad)).state
  exact ⟨⟨s,rfl,rfl⟩,fun _ => ⟨s,rfl,trivial⟩⟩

end
end CoastlineQ.Own.OutControl
#print axioms CoastlineQ.Own.OutControl.law
#print axioms CoastlineQ.Own.OutControl.init
