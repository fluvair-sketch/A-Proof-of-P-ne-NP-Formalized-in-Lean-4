import OrderBasis

/-! Matrix equality after the explicit same middle-word permutation.
It fixes each of the marked ten positions in the two measured sets.
No direction is recovered by the aggregate charges. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open PNP.KernelTensor (matrix)
open Positive.Lap (mask ledger miss chosen)
open Shores (span)
open scoped Classical
noncomputable section
variable {z : W} {f g : W → W}

theorem chosen_transfer {d : Bool} {x : W}
    (q : code d z∈Positive.Lap.solved f ↔ code (!d) z∈Positive.Lap.solved g)
    (h : chosen f (code d z) x) :
    chosen g (code (!d) z) (reindex (dim d z) x) := by
  obtain ⟨e,u⟩ := h
  let b := Positive.Lap.mid (code d z) x
  have p : miss g (code (!d) z) (perm b) := ⟨(probe _ _ _).mp u.1,mt q.mpr u.2⟩
  have w := (Positive.Lap.recover p.1.2.1.1).2
  rw [e,named d z u.1.2.1.1]
  exact ⟨(congrArg (Positive.Lap.ticket _) w).symm,w.symm ▸ p⟩

theorem transport (q : code false z∈Positive.Lap.solved f ↔ code true z∈Positive.Lap.solved g)
    (i : pos false z) :
    i∈mask f (code false z) ↔ basis z i∈mask g (code true z) := by
  rw [Positive.Lap.in_mask,Positive.Lap.in_mask]
  constructor
  · intro h
    change chosen g _ (Positive.Lap.word (indexAt false z i))
    rw [event];exact chosen_transfer (d:=false) q h
  intro h
  have t := chosen_transfer (d:=true) q.symm h
  have inv : indexAt true z (basis z i)=i := (basis z).symm_apply_apply i
  rw [←event,inv] at t
  exact t

def tensors (z : W) (f g : W → W) :=
  ∀ a : Weave.Anchored.Rows, Weave.Anchored.Accepts a → ∀ i j : pos false z,
    let p := (ledger f (code false z)).run
    let q := (ledger g (code true z)).run
    let l := basis z i
    let r := basis z j
    (matrix a (span (code false z))+p.F-p.Zhat) i j=
      (matrix a (span (code true z))+q.F-q.Zhat) l r ∧
    (p.Zhat-p.F) i j=(q.Zhat-q.F) l r

theorem tensor (q : code false z∈Positive.Lap.solved f ↔ code true z∈Positive.Lap.solved g) :
    tensors z f g := by
  intro a h i j
  have u := Positive.Lap.settle f (code false z)
  have v := Positive.Lap.settle g (code true z)
  dsimp only
  rw [PNP.KernelTensor.matrix_eq h,PNP.KernelTensor.matrix_eq h,u.2.1,v.2.1,
    u.2.2.1,v.2.2.1]
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply,Matrix.zero_apply,
    LapPrice.diagonalOn,Matrix.of_apply,(basis z).injective.eq_iff,←transport q i,and_self]

theorem two_controls (w : W) (long : 8≤w.length) :
    let z := Free.board w
    tensors z Positive.self Positive.self ∧ tensors z (reply crown) (reply crown) ∧
    charges (reply crown) (code false z)=charges (reply crown) (code true z) ∧
    ∀ i<10, reindex (dim false z) (Positive.Lap.ticket (code false z) (name z i)) =
      Positive.Lap.ticket (code true z) (name z i) := by
  let z := Free.board w
  have never (x : W) : x∉Positive.Lap.solved Positive.self :=
    mt (Positive.self_test _ _).mp (Positive.Lap.outside x)
  have h (d) : family (code d z) := ⟨w,d,rfl⟩
  have good (d) : code d z∈Positive.Lap.solved (reply crown) :=
    (control.2.1.2 _ (h d) _ ((Positive.Lap.probe_yes _).mpr
      ((ThreeSAT.mem_language_iff_witness _).mpr ⟨_,(output d w).1⟩))).1
  refine ⟨tensor (iff_of_false (never _) (never _)),tensor (iff_of_true (good _) (good _)),?_,?_⟩
  · change charges _ (code false z)=charges _ (code true z)
    rw [(paid control (h false)).1,(paid control (h true)).1]
    simp only [Positive.Lap.fullPrice,Positive.Lap.precision,span,len]
  intro i t
  have u : (name z i).length=dim false z :=
    (Shape.accepted (is_witness (w:=w) false (i:=i) (by omega))).1
  change reindex _ (Positive.Lap.ticket (code false z) (name z i))=_
  rw [named false z u,fixed_name];rfl

end
end KnotRoundTrip.Next.Spot.Ordered
