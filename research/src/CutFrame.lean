import LevelStandard

/-! Use the true frozen trace. The private physical step lemmas
from Elevator/QuantEarlyTrace.lean are exposed locally for this
application, through the "safe" lemma. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section

def frame (P : Packet) (j : ℕ) := (Elevator.Third.tick P.D.toTM)^[j] P.cfg

theorem nextFrame (P : Packet) (j : ℕ) :
    frame P (j+1) = Elevator.Third.tick P.D.toTM (frame P j) :=
  Function.iterate_succ_apply' _ _ _

variable {P : Packet} {j k : ℕ}

theorem frozen (le : j≤k) (stop : P.D.toTM.halted (frame P j)) :
    frame P k = frame P j := by
  induction k, le using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [nextFrame,ih,Elevator.Third.stopped _ stop]

theorem moving (go : ¬P.D.toTM.halted (frame P j)) :
    P.D.toTM.step (frame P j) = some (frame P (j+1)) := by
  rw [nextFrame,Elevator.Third.tick,TM.step,ite_eq_right go]
  rfl

theorem radius (p : ℕ) (d : Dir3) : moveIndex p d ≤ p+1 := by
  cases d <;> simp [moveIndex]
  omega

theorem fields (P : Packet) {B : ℕ} (base : metaAtMost B (viewMeta P.cfg)) (j : ℕ) :
    (frame P j).input.cells=P.cfg.input.cells ∧ metaAtMost (B+j) (viewMeta (frame P j)) := by
  induction j with
  | zero => exact ⟨rfl,base⟩
  | succ j ih =>
    obtain ⟨input,i,w,o⟩ := ih
    by_cases halt : P.D.toTM.halted (frame P j)
    · rw [frozen (Nat.le_succ _) halt]
      exact ⟨input,i.trans (by omega),w.trans (by omega),o.trans (by omega)⟩
    obtain ⟨same,pos,_⟩ := exactLocalStep (moving halt) input
    refine ⟨same,?_⟩
    rw [pos]
    exact ⟨(radius _ _).trans (by omega),(radius _ _).trans (by omega),
      (radius _ _).trans (by omega)⟩

theorem changedHead (P : Packet) (j : ℕ) (a : Writable)
    (diff : viewCell (frame P (j+1)) a ≠ viewCell (frame P j) a) :
    a = .work (viewMeta (frame P j)).workHead ∨ a = .out (viewMeta (frame P j)).outHead := by
  by_cases halt : P.D.toTM.halted (frame P j)
  · exact (diff (by rw [frozen (Nat.le_succ _) halt])).elim
  rw [(exactLocalStep (moving halt) rfl).2.2 a] at diff
  cases a with
  | work i =>
    rw [nextCell] at diff
    split at diff
    · rename_i write
      exact Or.inl (congrArg Writable.work write.2)
    · exact (diff rfl).elim
  | out i =>
    rw [nextCell] at diff
    split at diff
    · rename_i write
      exact Or.inr (congrArg Writable.out write.2)
    · exact (diff rfl).elim

theorem safe (h : Negative P.D P.w P.d P.cfg) (j : ℕ)
    (stop : P.D.toTM.halted (frame P j)) : viewCell (frame P j) (.out 1) ≠ Γ.one := by
  obtain ⟨T,f,path,halt,no⟩ := h.trace
  have done : frame P T = f := Elevator.Third.sim _ path
  have eq : frame P j = f := by
    rcases le_total T j with le|le
    · have endAt : P.D.toTM.halted (frame P T) := by rw [done];exact halt
      exact (frozen le endAt).trans done
    · exact (frozen le stop).symm.trans done
  rw [eq]
  exact no


variable {B H u : ℕ}
def Limited (P : Packet) (B : ℕ) :=
  metaAtMost B (viewMeta P.cfg) ∧
    ∀ a, B≤Verdict.num a → viewCell P.cfg a=Γ.blank

theorem outside (p : Limited P B) (j : ℕ) (a : Writable)
    (b : B+j≤Verdict.num a) : viewCell (frame P j) a=Γ.blank := by
  induction j with
  | zero => exact p.2 a (by omega)
  | succ j ih =>
    by_cases h : viewCell (frame P (j+1)) a=viewCell (frame P j) a
    · exact h.trans (ih (by omega))
    obtain ⟨_,_,w,o⟩ := fields P p.1 j
    rcases changedHead P j a h with rfl|rfl <;> rw [Verdict.num] at b <;> omega

theorem reached (j : ℕ) (h : ¬P.D.toTM.halted (frame P j)) :
    P.D.toTM.reachesIn j P.cfg (frame P j) := by
  induction j with
  | zero => exact .zero
  | succ j ih =>
    have v : ¬P.D.toTM.halted (frame P j) := by
      intro k
      apply h
      rw [frozen (Nat.le_succ _) k]
      exact k
    exact P.D.toTM.reachesIn_trans (ih v) (.step (moving v) .zero)

end
end KnotRoundTrip.Next.Shore.Cut
