import ExitControl

/-! The two different forms of sequential composition preserve the
last writer. The fused entry takes one step of the next machine. -/
namespace KnotRoundTrip.Next.Shore.Verdict
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {k j t w n pad : ℕ} {A B M : TM 1}

def extend (A : TM 1) {B : TM 1} (F : Rule B) : Monitor (A.Q ⊕ B.Q) where
  valid := Sum.elim (fun _ => True) (fun q => F.valid q ∧ q≠B.qhalt)
  armed := Sum.elim (fun _ => False) F.armed
  hot := Sum.inr F.hot

theorem right_step (A : TM 1) (F : Rule B) {q : B.Q} (u : F.valid q) (i w o : Γ) :
    let d := B.δ q i (fun _ => w) o
    Ok (extend A F) (Sum.inr B.qhalt) (.inr q) (.inr d.1) o d.2.2.1 := by
  have v := F.move q u i w o
  dsimp only
  refine ⟨fun e => ?_,fun e => ?_⟩
  · have k := mt (congrArg (Sum.inr (α:=A.Q))) e
    obtain ⟨s,t⟩ := v.1 k
    exact ⟨⟨s,k⟩,t⟩
  obtain ⟨s,t⟩ := v.2 (Sum.inr.inj e)
  exact ⟨s,fun z => congrArg Sum.inr (t z)⟩

theorem fused_step (A : TM 1) (F : Rule B) (q : A.Q) (i w o : Γ) :
    let d := B.δ B.qstart i (fun _ => w) o
    Ok (extend A F) (Sum.inr B.qhalt) (.inl q) (.inr d.1) o d.2.2.1 := by
  have u := right_step A F F.start.1 i w o
  exact ⟨u.1,fun k => False.elim (F.start.2.1 (u.2 k).1)⟩

def thenRun (A : TM 1) (F : Rule B) : Rule (seqTM A B) where
  toMonitor := extend A F
  start := ⟨trivial,fun e => e,Sum.inl_ne_inr⟩
  move := by
    intro q
    cases q with
    | inl q =>
      intro _ i w o
      simp only [seqTM]
      split
      · exact ⟨fun _ => ⟨⟨F.start.1,F.start.2.2⟩,fun g => False.elim (F.start.2.1 g)⟩,
          fun e => False.elim (F.start.2.2 (Sum.inr.inj e))⟩
      exact ⟨fun _ => ⟨trivial,fun g => False.elim g⟩,
        fun e => False.elim (Sum.inl_ne_inr e)⟩
    | inr q =>
      intro v i w o
      change F.valid q ∧ q≠B.qhalt at v
      simp only [seqTM,ite_eq_right v.2]
      exact right_step A F v.1 i w o

def fused (A : TM 1) (F : Rule B) : Rule (fusedSeqTM A B) where
  toMonitor := extend A F
  start := ⟨trivial,fun e => e,Sum.inl_ne_inr⟩
  move := by
    intro q
    cases q with
    | inl q =>
      intro _ i w o
      simp only [fusedSeqTM]
      split
      · exact fused_step _ _ q i w o
      exact ⟨fun _ => ⟨trivial,fun g => False.elim g⟩,
        fun e => False.elim (Sum.inl_ne_inr e)⟩
    | inr q =>
      intro v i w o
      change F.valid q ∧ q≠B.qhalt at v
      exact right_step A F v.1 i w o

def built (D : TM k) : Rule (nativePackedCompilerTM D) :=
  thenRun nativePacketPrepTM (fused cleanupReplayTM (thenRun (packedPacketReplayTM D) (last k)))

theorem beginning (D : TM k) (d : TMDesc) (junk : List Bool) :
    let s := (nativeCompilerCheckpoint D d junk).state
    (built D).valid s ∧ ¬(built D).armed s := ⟨trivial,fun e => e⟩

end
end KnotRoundTrip.Next.Shore.Verdict
