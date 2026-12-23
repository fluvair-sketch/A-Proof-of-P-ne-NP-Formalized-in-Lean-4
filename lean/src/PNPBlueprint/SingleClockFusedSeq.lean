import Complexitylib.Models.TuringMachine.Hoare

namespace PNPBlueprint.FixedAlternation
open Complexity Complexity.TM

/-- Sequential splice that fuses the first active step of B into the
handoff. No idle transition intervenes when the physical heads are
at their origin markers. The right-of-marker rule is B's own rule. -/
def fusedSeqTM {k : Nat} (A B : TM k) : TM k :=
  haveI : Fintype A.Q := A.finQ
  haveI : Fintype B.Q := B.finQ
  haveI : DecidableEq A.Q := A.decEq
  haveI : DecidableEq B.Q := B.decEq
  { Q := A.Q ⊕ B.Q
    qstart := .inl A.qstart
    qhalt := .inr B.qhalt
    δ := fun q i w o =>
      match q with
      | .inl a =>
        if a = A.qhalt then
          let r := B.δ B.qstart i w o
          (Sum.inr r.1,r.2)
        else
          let r := A.δ a i w o
          (Sum.inl r.1,r.2)
      | .inr b =>
        let r := B.δ b i w o
        (Sum.inr r.1,r.2)
    δ_right_of_start := by
      intro q i w o
      cases q with
      | inl a =>
        by_cases h : a = A.qhalt
        · simpa [h] using B.δ_right_of_start B.qstart i w o
        · simpa [h] using A.δ_right_of_start a i w o
      | inr b => exact B.δ_right_of_start b i w o }

def fusedLeft {k : Nat} (A B : TM k) (c : Cfg k A.Q) :
    Cfg k (fusedSeqTM A B).Q :=
  ⟨.inl c.state,c.input,c.work,c.output⟩

def fusedRight {k : Nat} (A B : TM k) (c : Cfg k B.Q) :
    Cfg k (fusedSeqTM A B).Q :=
  ⟨.inr c.state,c.input,c.work,c.output⟩

private theorem left_step {k : Nat} (A B : TM k) {c d : Cfg k A.Q}
    (h : A.step c = some d) :
    (fusedSeqTM A B).step (fusedLeft A B c) = some (fusedLeft A B d) := by
  by_cases hh : c.state = A.qhalt
  · simp [TM.step, hh] at h
  · rw [TM.step, if_neg hh] at h
    have e := Option.some.inj h
    rw [← e]
    simp [TM.step, fusedSeqTM, fusedLeft, hh]

private theorem right_step {k : Nat} (A B : TM k) {c d : Cfg k B.Q}
    (h : B.step c = some d) :
    (fusedSeqTM A B).step (fusedRight A B c) = some (fusedRight A B d) := by
  by_cases hh : c.state = B.qhalt
  · simp [TM.step, hh] at h
  · rw [TM.step, if_neg hh] at h
    have e := Option.some.inj h
    rw [← e]
    simp [TM.step, fusedSeqTM, fusedRight, hh]

private theorem boundary_step {k : Nat} (A B : TM k) {c : Cfg k A.Q}
    (hh : A.halted c) {d : Cfg k B.Q}
    (h : B.step ⟨B.qstart,c.input,c.work,c.output⟩ = some d) :
    (fusedSeqTM A B).step (fusedLeft A B c) = some (fusedRight A B d) := by
  have hh' : c.state = A.qhalt := hh
  by_cases hB : B.qstart = B.qhalt
  · simp [TM.step, hB] at h
  · rw [TM.step, if_neg (show (⟨B.qstart,c.input,c.work,c.output⟩ : Cfg k B.Q).state ≠
      B.qhalt from hB)] at h
    have e := Option.some.inj h
    rw [← e]
    simp [TM.step, fusedSeqTM, fusedLeft, fusedRight, hh']

private theorem fused_left_run {k : Nat} (A B : TM k) {t : Nat} {c d : Cfg k A.Q}
    (h : A.reachesIn t c d) : (fusedSeqTM A B).reachesIn t
      (fusedLeft A B c) (fusedLeft A B d) := by
  induction h with
  | zero => exact .zero
  | step hs _ ih => exact .step (left_step A B hs) ih

private theorem fused_right_run {k : Nat} (A B : TM k) {t : Nat} {c d : Cfg k B.Q}
    (h : B.reachesIn t c d) : (fusedSeqTM A B).reachesIn t
      (fusedRight A B c) (fusedRight A B d) := by
  induction h with
  | zero => exact .zero
  | step hs _ ih => exact .step (right_step A B hs) ih

theorem fusedSeq_run {k : Nat} (A B : TM k) {t u : Nat}
    {c d : Cfg k A.Q} {f : Cfg k B.Q}
    (hA : A.reachesIn t c d) (hhalt : A.halted d)
    (hB : B.reachesIn (u+1) ⟨B.qstart,d.input,d.work,d.output⟩ f) :
    (fusedSeqTM A B).reachesIn (t+(u+1)) (fusedLeft A B c) (fusedRight A B f) := by
  cases hB with
  | step hs ht =>
    exact (fusedSeqTM A B).reachesIn_trans (fused_left_run A B hA)
      (.step (boundary_step A B hhalt hs) (fused_right_run A B ht))

#print axioms fusedSeq_run
end PNPBlueprint.FixedAlternation
