import PNP.Weaving
import PNP.KernelTensor
import PNP.MarkedSweep

/-!
The mathematical boundary between the two parts of the proposed proof.
`Joint` retains the actual tensor of the chosen source.  The remaining
question is not whether the kernel can be recognized, but whether a fixed
uniform protecting algorithm would provide the required strict saving.
This file contains no admitted proof. The open implication is a parameter.
-/
namespace PNP.ArithmeticTransfer
noncomputable section
open PNP.Replay
open PNP.Weaving (Supply)

/-- The original first instruction is supplied by the kernel, not by a
second, unrelated reference matrix. The fast total is shared by both bills. -/
structure Joint (s : Supply) (n : ℕ) where
  run : Run (3*n)
  first : Bill (E:=3*n)
    (KernelTensor.matrix s.middle n + run.F - run.Zhat)
  second : Bill (E:=3*n) (run.Zhat - run.F)

variable {s : Supply} {n : ℕ}

def Joint.charge (u : Joint s n) (q : ℕ) := u.first.price q + u.second.price q

def Joint.precise (u : Joint s n) (q : ℕ) : Prop :=
  Determinant.Divisible q (u.first.G + u.second.G) ∧
  ∀ i j, |(u.first.L + u.second.L) i j| ≤ 1 / (2 : ℝ)^q

/-- The transport is along equality of the source tensors. All billed terms,
heights, widths, signed errors and the common replacement stay unchanged. -/
def Joint.toBook (u : Joint s n) : Book (3*n) where
  run := u.run
  first := {
    count := u.first.count
    parts := u.first.parts
    G := u.first.G
    L := u.first.L
    identity := by
      have h := u.first.identity
      exact (congrArg (fun M => M + u.run.F - u.run.Zhat)
        (KernelTensor.matrix_eq s.legal n).symm).trans h
  }
  second := u.second

theorem joint_lower (u : Joint s n) {q : ℕ} (hn : 0 < n) (hq : 4 * (3*n) ≤ q)
    (h : u.precise q) : q * 2^(3*n) ≤ u.charge q :=
  total_lower u.toBook (by omega) hq h

/-- One scale, one authorized source, one pair of independent external ports.
No universal acceleration or simultaneous selection of different replacements.
The existential data here record mathematical *outputs*, not algorithms for
producing them. A source construction would have to justify the two bills. -/
def Discounted : Prop :=
  ∃ (s : Supply) (n q : ℕ) (u : Joint s n),
    0 < n ∧ 4 * (3*n) ≤ q ∧ u.precise q ∧ u.charge q < q * 2^(3*n)

theorem not_discounted : ¬ Discounted := by
  rintro ⟨s,n,q,u,hn,hq,ha,lt⟩
  exact Nat.not_lt_of_ge (joint_lower u hn hq ha) lt

/-- This is the unresolved upstream obligation, not an extra law of matrices. -/
def SourceTransfer : Prop := Nonempty Supply → Discounted

/-- Honesty check: until a construction is supplied, naming this implication
has not reduced the difficulty of excluding the uniform protecting algorithm. -/
theorem source_iff_no_supply : SourceTransfer ↔ ¬ Nonempty Supply := by
  exact ⟨fun src input => not_discounted (src input), fun hn input => (hn input).elim⟩

/-- No conclusion of this file relies on typechecking an admitted statement. -/
theorem supply_of_collapse (he : Complexity.P = Complexity.NP) : Nonempty Supply := by
  have noBoundary := Projection.collapse_iff.mp he
  obtain ⟨u,hu⟩ := Transfer.fixed_reader ClockBridge.markedSweep noBoundary
  obtain ⟨s,_,_⟩ := Weaving.supply_of_reader hu Weave.OddCube.delta rfl
  exact ⟨s⟩

/-- Genuine standard classes. No replacement of P by a restricted circuit class. -/
theorem separation_of_transfer (src : SourceTransfer) : Complexity.P ≠ Complexity.NP := by
  intro he
  have supply := supply_of_collapse he
  obtain ⟨s,n,q,u,hn,hq,ha,lt⟩ := src supply
  exact Nat.not_lt_of_ge (joint_lower u hn hq ha) lt

end
end PNP.ArithmeticTransfer
