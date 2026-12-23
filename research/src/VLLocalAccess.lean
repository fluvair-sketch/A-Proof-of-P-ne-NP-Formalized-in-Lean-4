import VLLocalPacket

/-!
For every fixed k, allow any FP-decoded raw fields, without fixing the
word-length bound. This is an entry test, not an efficient algorithm for
finding a packet satisfying all the checks.
-/
namespace VerifierLift.Local
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open Source (Word)
open LivePairs (Query view)
variable {k : ℕ} {I : Type} [Fintype I] {P : Word → I → Prop}

private theorem each (h : ∀ i, FPPred (fun z => P z i)) :
    FPPred (fun z => ∀ i, P z i) := by
  suffices ∀ s : Finset I, FPPred (fun z => ∀ i∈s, P z i) from
    (this Finset.univ).of_iff fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (FPPred.const True).of_iff fun _ => by simp
  | insert i s _ ih => exact ((h i).and ih).of_iff fun _ => by simp

private theorem one (h : ∀ i, FPPred (fun z => P z i)) :
    FPPred (fun z => ∃ i, P z i) :=
  (each (P:=fun z i => ¬P z i) (fun i => (h i).not)).not.of_iff (fun _ => by simp)

private theorem cond {p q : Word → Prop} (h : FPPred p) (b : FPPred q) :
    FPPred (fun z => p z → q z) :=
  (h.not.or b).of_iff (fun _ => by tauto)

structure Readable (g : Word → Query) : Prop where
  first : (fun z => (g z).1)∈FP
  second : (fun z => (g z).2)∈FP

variable {f g : Word → Query} {w : Word → Word}

theorem Readable.add (a : Readable f) (b : Bool) : Readable (fun z => next (f z) b) :=
  ⟨a.first,Cobham.appendFn_mem_FP a.second (constFn_mem_FP [b])⟩

theorem Readable.complete (a : Readable f) :
    FPPred (fun z => SAT.ThreeSAT.Witness (f z).1 (f z).2) := by
  have chk : FPPred (fun z => z∈pairLang SAT.ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P
  exact (chk.comp (mem_FP_pair a.first a.second)).of_iff (fun _ => mem_pairLang_pair _ _ _)

theorem Readable.time (a : Readable f) : UnaryFn (fun z => height (f z)) :=
  (UnaryFn.length a.first).sub (UnaryFn.length a.second)

theorem Readable.ends (a : Readable f) : FPPred (fun z => usable (f z)) := by
  have h : FPPred (fun z => boundary (f z)) :=
    a.complete.or (((a.add false).complete).or ((a.add true).complete))
  have eq : FPPred (fun z => height (f z)=0) :=
    (FPPred.le a.time (UnaryFn.const 0)).of_iff fun _ => by simp
  exact cond eq h.not

theorem Readable.key (a : Readable f) (b : Readable g) (k : ℕ) :
    FPPred (fun z => view k (f z)=view k (g z)) :=
  Board.sig_fp k (mem_FP_pair a.first a.second) (mem_FP_pair b.first b.second)

theorem Readable.eq (a : Readable f) (b : Readable g) :
    FPPred (fun z => f z=g z) :=
  ((Board.eq_fp a.first b.first).and (Board.eq_fp a.second b.second)).of_iff
    fun _ => Prod.ext_iff.symm

theorem accessible (k : ℕ) {q : Word → Key k → Query}
    (rows : ∀ i, Readable (fun z => q z i)) (root : Readable f) (proof : w∈FP) :
    FPPred (fun z => check k (q z) (f z) (w z)) := by
  have witness : FPPred (fun z => Follow.Ext (f z) (w z)) :=
    Board.ext_fp root.first root.second proof
  have matchRoot : FPPred (fun z => ∃ i, view k (q z i)=view k (f z)) :=
    one fun i => (rows i).key root k
  have unique : FPPred (fun z => ∀ i j, view k (q z i)=view k (q z j) → q z i=q z j) :=
    each fun i => each fun j => cond ((rows i).key (rows j) k) ((rows i).eq (rows j))
  have halt : FPPred (fun z => ∀ i, usable (q z i)) := each fun i => (rows i).ends
  have down : FPPred (fun z => ∀ i, 0<height (q z i) → ∀ b, ∃ j,
      view k (q z j)=view k (next (q z i) b) ∧ height (q z j)<height (q z i)) :=
    each fun i => cond (FPPred.lt (UnaryFn.const 0) (rows i).time)
      (each fun b => one fun j => ((rows j).key ((rows i).add b) k).and
        (FPPred.lt (rows j).time (rows i).time))
  exact witness.and (matchRoot.and (unique.and (halt.and down)))

end
end VerifierLift.Local
