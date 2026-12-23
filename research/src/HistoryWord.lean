import HistoryGauge
import KnotBraid
import Complexitylib.Classes.P.Defs

/-! A specific orientation rule, declared by the prover. Record
the changes of the first output cell of the actual TM. Entering
symbol one contributes +1, leaving it −1. No charge or drawing
determines the rule. -/
namespace KnotRoundTrip.Next.History
open Complexity
open scoped Classical
noncomputable section
open B2 (Diagram)
abbrev W := List Bool
def bit {r : ℕ} {Q : Type} (c : Cfg r Q) := decide (c.output.cells 1=Γ.one)
def value (b : Bool) : ℤ := if b then 1 else 0
def change (a b : Bool) : Diagram := if a=b then [] else [b]
def inverse (w : Diagram) := w.reverse.map Bool.not

theorem single (a b : Bool) : B2.exp (change a b)=value b-value a ∧
    (change a b).length≤1 ∧ change b a=inverse (change a b) := by
  cases a <;> cases b <;> decide

theorem opposite (w : Diagram) : B2.exp (inverse w)= -B2.exp w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have p : inverse (b::w)=inverse w++[!b] := by simp [inverse]
    rw [p,B2.stack,ih,B2.exp]
    cases b <;> simp [B2.exp,B2.step]

variable {r : ℕ} {Q : Type}
inductive Trace (M : TM r) :
    ℕ → Cfg r M.Q → Cfg r M.Q → Diagram → Prop where
  | stop (x : Cfg r M.Q) : Trace M 0 x x []
  | tick {x y z : Cfg r M.Q} {n : ℕ} {d : Diagram} (p : M.step x=some y)
      (q : Trace M n y z d) : Trace M (n+1) x z (change (bit x) (bit y)++d)

variable {M : TM r} {x y : Cfg r M.Q} {n : ℕ} {d : Diagram}

theorem extract (p : M.reachesIn n x y) : ∃ d, Trace M n x y d := by
  induction p with
  | zero => exact ⟨_,.stop _⟩
  | step v _ ih =>
    obtain ⟨d,h⟩ := ih
    exact ⟨_,.tick v h⟩

theorem measured (p : Trace M n x y d) :
    M.reachesIn n x y ∧ d.length≤n ∧ B2.exp d=value (bit y)-value (bit x) := by
  induction p with
  | stop => exact ⟨.zero,le_rfl,(sub_self _).symm⟩
  | @tick x y z t l mv _ ih =>
    have u := single (bit x) (bit y)
    refine ⟨.step mv ih.1,?_,?_⟩
    · rw [List.length_append];omega
    rw [B2.stack,u.1,ih.2.2];omega

theorem start (M : TM r) (x : W) : bit (M.initCfg x)=false := rfl

def presents (M : TM r) (b : ℕ → ℕ) (x : W) (d : Diagram) :=
  ∃ y n, n≤b x.length ∧ Trace M n (M.initCfg x) y d ∧ M.halted y

theorem realized {L : Language} {b : ℕ → ℕ} (p : M.DecidesInTime L b) (x : W) :
    ∃ d, presents M b x d := by
  obtain ⟨y,t,l,h,q,_⟩ := p x
  obtain ⟨d,r⟩ := extract h
  exact ⟨_,_,_,l,r,q⟩

theorem right_value {L : Language} {b : ℕ → ℕ} (p : M.DecidesInTime L b) (x : W) :
    ∃ d, presents M b x d ∧ d.length≤b x.length ∧
      B2.exp d=(if x∈L then 1 else 0) ∧
      B2.links (B2.exp (d++inverse d)) 0 ∧
      B2.links (B2.exp (d++d)) (if x∈L then 1 else 0) := by
  obtain ⟨y,t,l,h,q,v,u⟩ := p x
  obtain ⟨d,r⟩ := extract h
  have e := (measured r).2.2
  rw [start,show value false=0 from rfl,sub_zero] at e
  have c : B2.exp d=(if x∈L then 1 else 0) := by
    rw [e]
    by_cases h : x∈L
    · simp [value,bit,h,v h]
    simp [value,bit,h,u h]
  exact ⟨d,⟨y,t,l,r,q⟩,(measured r).2.1.trans l,c,
    by simp [B2.links,B2.stack,opposite],
    by rw [B2.links,B2.stack,c,←two_mul]⟩

end
end KnotRoundTrip.Next.History
