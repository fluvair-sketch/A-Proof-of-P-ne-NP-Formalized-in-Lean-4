import OwnBatch

/-! A linear-size decoder on absolute original wires. Share the
quotient decoder for consecutive integers. No lookup by an unpaid
time or address forms part of the construction. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.CircuitCode
open scoped Classical
noncomputable section

variable {X : Type} {S : Inputs X} {C D : RawCircuit} {w k : ℕ}

def Digit (v : X → ℕ) (j : ℕ) (x : X) := v x / 2^j % 2=1

structure Field (S : Inputs X) (C : RawCircuit) (w : ℕ) (v : X → ℕ) : Prop where
  fit : ∀ x, v x<2^w
  reads : ∀ i<w, Has S C (Digit v i)

variable {v : X → ℕ}

theorem Field.half (a : Field S C (w+1) v) :
    Field S C w (fun x => v x/2) := by
  constructor
  · intro x
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<(2:ℕ))).mpr
    rw [←pow_succ]
    exact a.fit _
  intro i lt
  apply (a.reads (i+1) (by omega)).change
  intro x
  simp only [Digit,Nat.div_div_eq_div_mul,pow_succ']

theorem Field.keep (f : Field S C w v) (e : More S C D k) : Field S D w v :=
  ⟨f.fit,fun i l => e.keep (f.reads i l)⟩

theorem decode (wf : C.TopologicallyWellFormed S.w) (f : Field S C w v) (n : ℕ) :
    ∃ D, More S C D (2*n+2*w+1) ∧ ∀ j<n, Has S D (fun x => v x=j) := by
  induction w generalizing n v with
  | zero =>
    obtain ⟨D,e,h⟩ := (constant S C True).make wf
    -- Handle arbitrary n, including requested entries above the word range.
    by_cases l : n≤1
    · refine ⟨D,e.le (by omega),fun j b => h.change ?_⟩
      intro x
      have g := f.fit x
      rw [pow_zero] at g
      simp [show j=0 by omega,show v x=0 by omega]
    obtain ⟨E,g,p⟩ := constant S C False D 1 e
    refine ⟨E,(e.trans g).le (by omega),fun j _ => ?_⟩
    have zero (x) : v x=0 := by
      have q := f.fit x
      rw [pow_zero] at q;omega
    by_cases b : j=0
    · exact (g.keep h).change (by simp [b,zero])
    exact p.change (by simp [zero,Ne.symm b])
  | succ w ih =>
    obtain ⟨D,e,q⟩ := ih f.half ((n+1)/2)
    have low := e.keep (f.reads 0 (Nat.succ_pos _))
    let P : ℕ → X → Prop := fun j x => v x=j
    have entry (j : ℕ) (l : j∈Finset.range n) : Calc S D 1 (P j) := by
      have small := Finset.mem_range.mp l
      have upper := q (j/2) (by omega)
      by_cases odd : j%2=1
      · apply (upper.calc.and low.calc).adjust le_rfl
        intro x
        simp only [P,Digit,pow_zero,Nat.div_one]
        omega
      refine upper.calc.pair low.calc .and false true ?_
      intro x
      apply Bool.eq_iff_iff.mpr
      simp [P,Digit,RawGate.eval]
      omega
    obtain ⟨E,g,r⟩ := batch (P:=P) _ entry e.top
    rw [Finset.card_range] at g
    exact ⟨E,(e.trans g).le (by omega),fun j l => r j (Finset.mem_range.mpr l)⟩

def Bank (S : Inputs X) (C : RawCircuit) (n : ℕ) (v : X → ℕ) :=
  ∀ j≤n, Has S C (fun x => v x=j)

theorem Bank.keep {n : ℕ} (a : Bank S C n v) (h : More S C D k) : Bank S D n v :=
  fun j e => h.keep (a j e)

theorem buy (wf : C.TopologicallyWellFormed S.w) (f : Field S C w v) (n : ℕ) :
    ∃ D, More S C D (2*n+2*w+3) ∧ Bank S D n v := by
  obtain ⟨D,e,q⟩ := decode wf f (n+1)
  exact ⟨D,e.le (by omega),fun i h => q i (by omega)⟩

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.decode
#print axioms CoastlineQ.Own.Bus.buy
