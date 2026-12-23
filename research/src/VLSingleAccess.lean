import VLSingleTensor

/-!
Compute a local scalar defect without evaluating SAT or a report
alphabet. This formal FP statement is for one fixed clocked rule,
with an arbitrary readable input query.
-/
namespace VerifierLift.Single
noncomputable section
open scoped Classical
open Complexity PNP PNP.TriangleSimulation
open LivePairs (Query)
open Source (Word)
variable {c : Probe} {f : Source.Word → Query}

private theorem any {T : Type} [Fintype T] {h : Source.Word → T → Prop}
    (a : ∀ i, FPPred (fun z => h z i)) : FPPred (fun z => ∃ i, h z i) := by
  suffices ∀ t : Finset T, FPPred (fun z => ∃ i∈t, h z i) from
    (this Finset.univ).of_iff fun _ => by simp
  intro t
  induction t using Finset.induction_on with
  | empty => exact (FPPred.const False).of_iff fun _ => by simp
  | insert i t _ ih => exact ((a i).or ih).of_iff fun _ => by simp

theorem output (d : 0<c.degree) (a : Local.Readable f) (v : ℕ) :
    FPPred (fun z => read c (f z)=v) :=
  (RollProbe.probe c d (fun i => i=v)).comp (mem_FP_pair a.first a.second)

theorem leaf_test (d : 0<c.degree) (a : Local.Readable f) :
    FPPred (fun z => read c (f z)=leaf (f z)) := by
  have b : FPPred (fun z => Local.boundary (f z)) :=
    a.complete.or (((a.add false).complete).or ((a.add true).complete))
  apply ((b.and (output d a 1)).or (b.not.and (output d a 0))).of_iff
  intro z
  by_cases h : Local.boundary (f z) <;> simp [leaf,h]

theorem internal (d : 0<c.degree) (a : Local.Readable f) :
    FPPred (fun z => read c (f z) + read c (Local.next (f z) false)*read c (Local.next (f z) true)
      = read c (Local.next (f z) false)+read c (Local.next (f z) true)) := by
  let q := fun z v => read c (Local.next (f z) v)
  let eq := fun z (i : Fin c.size × Fin c.size × Fin c.size) =>
    read c (f z)=i.1.val ∧ q z false=i.2.1.val ∧ q z true=i.2.2.val ∧
      i.1.val+i.2.1.val*i.2.2.val=i.2.1.val+i.2.2.val
  have fp : FPPred (fun z => ∃ i, eq z i) :=
    any fun i => (output d a i.1.val).and
      ((output d (a.add false) i.2.1.val).and ((output d (a.add true) i.2.2.val).and
        (FPPred.const _)))
  apply fp.of_iff
  intro z
  have le (u : Query) : read c u < c.size := (apex c.table.op (radius c.degree (pair u.1 u.2))
    (initial c.table.seed (pair u.1 u.2))).isLt
  constructor
  · rintro ⟨i,h,l,r,m⟩
    change read c (f z)+q z false*q z true=q z false+q z true
    rwa [h,l,r]
  · intro e
    exact ⟨(⟨_,le (f z)⟩,⟨_,le (Local.next (f z) false)⟩,
      ⟨_,le (Local.next (f z) true)⟩),rfl,rfl,rfl,e⟩

theorem access (d : 0<c.degree) (a : Local.Readable f) :
    FPPred (fun z => ¬law (read c) (f z)) := by
  have positive := FPPred.lt (UnaryFn.const 0) a.time
  apply (((positive.not.and (leaf_test d a)).or (positive.and (internal d a))).not).of_iff
  intro z
  by_cases e : Local.height (f z)=0
  · simp [e,law,left,right]
  · simp [law,left,right,e,Nat.pos_of_ne_zero e]

theorem at_slice (m d : ℕ) (pos : 0<d) {w : Source.Word → Raw m → Query}
    (rows : ∀ p, Local.Readable (fun z => w z p)) :
    FPPred (fun z => ∀ p : Raw m, bad d p (w z p)) := by
  have c : FPPred (fun z => ∃ p : Raw m, ¬bad d p (w z p)) :=
    any fun p => (access (c:=pin d p) pos (rows p)).not
  exact c.not.of_iff fun _ => by simp

end
end VerifierLift.Single
