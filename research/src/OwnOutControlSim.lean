import OwnOutSpec

/-! The simulator postpones a read-back of the original packet
symbol. Away from the marker every intervening phase leaves the
same output head parked. At the marker COMMIT reads back directly. -/
namespace CoastlineQ.Own.OutControl
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section

theorem keep (o : Γ) : (readBackWrite o).toΓ = o ∨ o=Γ.start := by
  by_cases h : o=Γ.start
  · exact .inr h
  exact .inl (toΓ_readBackWrite_of_ne_start h)

def remembered (s o : Γ) := s=Γ.start ∨ s = o

theorem persist {s o : Γ} (h : remembered s o) (y : Γ)
    (move : idleDir o=Dir3.stay → y = o) : remembered s y := by
  rcases h with e|rfl
  · exact Or.inl e
  by_cases mark : s=Γ.start
  · exact Or.inl mark
  exact Or.inr (move (by simp [idleDir,mark])).symm

def Step (M : TM 1) (F : Colors M) (q : M.Q) (i w o : Γ) :=
  let a := M.δ q i (fun _ => w) o
  F.ok a.1 ∧ (a.2.2.1.toΓ = o ∨ o=Γ.start) ∧
    ∀ y : Γ, (a.2.2.2.2.2=Dir3.stay → y = o) → F.seen a.1 y

/-- For a left component we also protect the transition into its
own halt, which is still a live splice of the larger machine. -/
def Strong (M : TM 1) (F : Colors M) :=
  ∀ q i w o, q≠M.qhalt → F.ok q → F.seen q o → Step M F q i w o

variable {k : ℕ} (N : NTM k)

def valid : SimQ k N.Q → Prop
  | SimQ.rewind d => d.2.2.1.1=readBackWrite d.2.2.2.2.2.1
  | SimQ.scatter1 d => d.2.2.1.1=readBackWrite d.2.2.2.2.2.1
  | SimQ.scatter2 d => d.2.1.1=readBackWrite d.2.2.2.2.1
  | SimQ.commit d => d.2.1=readBackWrite d.2.2.2.2.2
  | _ => True

def matchesRead : SimQ k N.Q → Γ → Prop
  | SimQ.gather d => remembered d.2.2.2.1
  | SimQ.rewind d => remembered d.2.2.2.2.2.1
  | SimQ.scatter1 d => remembered d.2.2.2.2.2.1
  | SimQ.scatter2 d => remembered d.2.2.2.2.1
  | SimQ.commit d => remembered d.2.2.2.2.2
  | _ => fun _ => True

def packed : Colors (NTM.singleTapeSim N).toTM := ⟨valid N,matchesRead N⟩

theorem simulation (back : ∀ q i w o, (N.δ false q i w o).2.2.1=readBackWrite o) :
    Strong (NTM.singleTapeSim N).toTM (packed N) := by
  intro x i w o live ok seen
  rcases x with q | d | d | d | d | d | ⟨⟩
  · change Step (NTM.singleTapeSim N).toTM (packed N) (SimQ.run q) i w o
    simp only [Step,NTM.toTM,NTM.singleTapeSim,simDelta]
    split
    · exact ⟨trivial,keep o,fun _ _ => trivial⟩
    exact ⟨trivial,keep o,persist (s:=o) (o:=o) (Or.inr rfl)⟩
  · change Step (NTM.singleTapeSim N).toTM (packed N) (SimQ.gather d) i w o
    change remembered d.2.2.2.1 o at seen
    simp only [Step,NTM.toTM,NTM.singleTapeSim,simDelta,gatherStep]
    split
    · subst w
      exact ⟨back _ _ _ _,keep o,persist seen⟩
    split
    · exact ⟨trivial,keep o,persist seen⟩
    split <;> exact ⟨trivial,keep o,persist seen⟩
  · change Step (NTM.singleTapeSim N).toTM (packed N) (SimQ.rewind d) i w o
    change remembered d.2.2.2.2.2.1 o at seen
    simp only [Step,NTM.toTM,NTM.singleTapeSim,simDelta,NTM.SingleTape.rewindStep]
    split <;> exact ⟨ok,keep o,persist seen⟩
  · change Step (NTM.singleTapeSim N).toTM (packed N) (SimQ.scatter1 d) i w o
    change remembered d.2.2.2.2.2.1 o at seen
    simp only [Step,NTM.toTM,NTM.singleTapeSim,simDelta,scatter1Step]
    (repeat' split) <;> exact ⟨ok,keep o,persist seen⟩
  · change Step (NTM.singleTapeSim N).toTM (packed N) (SimQ.scatter2 d) i w o
    change remembered d.2.2.2.2.1 o at seen
    simp only [Step,NTM.toTM,NTM.singleTapeSim,simDelta,scatter2Step]
    (repeat' split) <;> exact ⟨ok,keep o,persist seen⟩
  · obtain ⟨q,c,e,di,s,t⟩ := d
    change c=readBackWrite t at ok
    change remembered t o at seen
    refine ⟨trivial,?_,fun _ _ => trivial⟩
    change (if t=Γ.start then readBackWrite o else c).toΓ = o ∨ o=Γ.start
    rcases seen with h|h
    · rw [ite_eq_left h]
      exact keep o
    rw [ok,h,ite_self]
    exact keep o
  exact (live rfl).elim

variable {j : ℕ} (A : TM j)

def replay : Colors (packedPacketReplayTM A) := packed (packetReplayTM A).toNTM

theorem replay_ok : Strong (packedPacketReplayTM A) (replay A) :=
  simulation (packetReplayTM A).toNTM (fun _ _ _ _ => rfl)

end
end CoastlineQ.Own.OutControl
#print axioms CoastlineQ.Own.OutControl.simulation
#print axioms CoastlineQ.Own.OutControl.replay_ok
