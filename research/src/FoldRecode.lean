import FoldChoice

/-! A single reversible Toffoli gate after the WHOLE compression,
now at an offset computed from z. It is an honest transformation
of raw legal candidate words, including arbitrary unused suffixes. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}

open Seam (toggleAt)
def flag (z w : W) := Assignment.get w (1+N z) && Assignment.get w (2+N z)
def flip (z w : W) := if flag z w then toggleAt (N z) w else w

theorem flip_fp {Z V : W → W} (p : Z∈FP) (q : V∈FP) : (fun t => flip (Z t) (V t))∈FP := by
  have l := size_fp.comp p
  have b := (FPPred.getBit q ((UnaryFn.const 1).add l)).and
    (FPPred.getBit q ((UnaryFn.const 2).add l))
  have h : FPPred (fun x => flag (Z x) (V x)=true) := b.of_iff fun _ => Bool.and_eq_true_iff.symm
  exact h.ite_mem_FP (Seam.toggle_fp q l) q

theorem rest (z w : W) (k : i≠N z) : Assignment.get (flip z w) i=Assignment.get w i := by
  unfold flip;split
  · exact Seam.other _ k
  rfl
theorem keep (z w : W) : flag z (flip z w)=flag z w := by
  rw [flag,rest _ _ (by omega),rest _ _ (by omega)];rfl
theorem reversible (z : W) : Function.Involutive (flip z) := by
  intro w
  rw [flip,keep,flip];split
  · exact Seam.twice _ _
  rfl
theorem size (z w : W) : (flip z w).length=w.length := by
  unfold flip;split
  · exact Seam.same_length _ _
  rfl

theorem at_origin (z w : W) :
    Assignment.get (flip z w) (N z)=(Assignment.get w (N z) ^^ flag z w) := by
  rw [flip]
  split
  · rename_i e
    have t : N z<w.length := by
      by_contra! n
      have p := (Bool.and_eq_true_iff.mp e).2
      rw [Assignment.get_of_length_le (by omega)] at p;contradiction
    rw [Seam.get_at t,e,Bool.xor_true]
  rename_i e;rw [Bool.eq_false_iff.mpr e,Bool.xor_false]
theorem changed (z w : W) :
    inside z (Assignment.get (flip z w))=Square.swap (inside z (Assignment.get w)) := by
  funext i
  by_cases e : i=0
  · subst i;rw [first,Square.label,first,at_origin];rfl
  rw [Square.same_bit e,later,later,rest _ _ (by omega)]

theorem switch (p : valid d z a) : valid (!d) z (Square.swap a) := by
  have k := p.1
  have v : Square.rule (!d) (Square.swap a 0) (Square.swap a 1) (Square.swap a 2) := by
    rw [Square.label,Square.same_bit (by decide : 1≠0),Square.same_bit (by decide : 2≠0)]
    revert k
    unfold Square.rule
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases d <;> decide
  refine ⟨v,?_,?_,Expand.control _ ?_ ?_ ?_ p.2.2.2⟩
  · rw [Square.same_bit (by decide : 1≠0),Square.same_bit (by decide : 3≠0)];exact p.2.1
  · rw [Square.same_bit (by decide : 3≠0),Square.same_bit (by decide : 4≠0)];exact p.2.2.1
  · rw [Square.same_bit (by decide : 3≠0)];exact id
  · rw [Square.same_bit (by decide : 2≠0)];exact id
  exact fun _ t => (Square.same_bit (by omega) _).symm

theorem forward (p : ThreeSAT.Witness (emit d z) w) :
    ThreeSAT.Witness (emit (!d) z) (flip z w) := by
  obtain ⟨l,t⟩ := (Inside.Channel.truth (Expand.shape _ _) _).mp p
  have k := (Expand.iff_solution d z (Assignment.get w)).mp t
  rw [emit,Inside.Channel.truth (Expand.shape _ _),size,←CNF.evalTotal_get_internal,Expand.iff_solution]
  have n : width (form (!d) z)=width (form d z) :=
    (aligned _ _).trans (aligned _ _).symm
  refine ⟨le_trans l n.ge,Overall.transfer k.1 (fun _ f => rest _ _ f.ne),?_,?_⟩
  · rw [changed];exact switch k.2.1
  unfold Expand.watches
  rw [rest _ _ (by omega),rest _ _ (by omega)]
  exact fun a b _ t => (rest _ _ t.ne).trans (k.2.2 a b _ t)
theorem bijection (d : Bool) (z w : W) :
    ThreeSAT.Witness (emit d z) w ↔ ThreeSAT.Witness (emit (!d) z) (flip z w) := by
  refine ⟨forward,fun p => ?_⟩
  have u := forward p
  rwa [Bool.not_not,reversible z w] at u
end
end KnotRoundTrip.Next.Overall.Fold
