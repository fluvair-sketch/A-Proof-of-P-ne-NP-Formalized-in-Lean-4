import LatchSelect

/-! A single uniform polynomial bound. Reconstruct all bits of
the winning address by finite, polynomially bounded comparisons.
Use the same threshold response on both printed boards. -/
namespace KnotRoundTrip.Next.Latch
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best ports Built Public)
open Flags (Graph startAt site wire)
open Spot.Free (board)
open Seam (post endAt)
open Shores (span payload)
open Chambers (width vertex trim)
open Chambers.Geo (Space cube corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {w z x v : W} {a b : TotalAssignment} {i j : ℕ}

open Fence (source extent_fp)
open BarrierRoundTrip.Positive (pack validPacket exhaustive all_by_max)
variable {Z V : W → W} {J K : W → ℕ}

theorem near_fp (u : Z∈FP) (j : UnaryFn J) :
    FPPred (fun z => near (source (Z z)) (J z)) := by
  have e := Fence.edge_fp u (UnaryFn.const 0) j
  have f := Fence.edge_fp u j (UnaryFn.const 0)
  refine ((FPPred.lt (UnaryFn.const 0) j).and ((FPPred.lt j (extent_fp.comp u)).and
    (e.not.and f.not))).of_iff fun z => ?_
  simp [near]

theorem digit_fp (u : Z∈FP) (j : UnaryFn J) (k : UnaryFn K) :
    FPPred (fun z => option (source (Z z)) (Z z) (J z) (K z)=true) := by
  have h := Flags.start_fp.comp u
  have r := h.add (extent_fp.comp u)
  have p := (FPPred.lt k (UnaryFn.const 3)).or ((FPPred.eq k (h.add j)).or
    (((FPPred.le r k).and (FPPred.lt k (r.add j))).or (FPPred.eq k (Fence.post_fp.comp u))))
  exact p.of_iff (fun _ => decide_eq_true_iff.symm)

theorem mark_fp (u : Z∈FP) (j : UnaryFn J) :
    (fun z => mark (source (Z z)) (Z z) (J z))∈FP := by
  have t := digit_fp (mem_FP_comp pairFst_mem_FP u) j.lift UnaryFn.index
  unfold mark
  apply bitwise_mem_FP (Fence.end_fp.comp u).mem_FP t.flag_mem_FP
  intro z i
  simp only [pairFst_pair,pairSnd_pair,Function.comp_apply,List.length_replicate]
  cases option (source (Z z)) (Z z) (J z) i <;> rfl

theorem offer_fp (u : Z∈FP) (j : UnaryFn J) : (fun z => offer (Z z) (J z))∈FP :=
  Carrier.address_fp (mem_FP_comp u (compiler false))
    ((near_fp u j).ite_mem_FP (mark_fp u j) (constFn_mem_FP anchor))
theorem some_fp {R : W → W → Prop} (p : Z∈FP)
    (r : ∀ (u v : W → W), u∈FP → v∈FP → FPPred (fun z => R (u z) (v z))) :
    FPPred (fun z => among (Z z) (R z)) := by
  have a := offer_fp (mem_FP_comp pairFst_mem_FP p) UnaryFn.index
  refine (FPPred.exists_lt (extent_fp.comp p) (r _ _ pairFst_mem_FP a)).of_iff fun z => ?_
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,among]

theorem highest_fp (u : Z∈FP) (p : V∈FP) : FPPred (fun z => highest (Z z) (V z)) :=
  (some_fp (R:=fun z q => Thread.leading (V z) q) u
    (fun _ _ s t => Thread.leading_fp (mem_FP_comp s p) t)).not
theorem at_fp (u : Z∈FP) (j : UnaryFn J) : FPPred (fun z => bitAt (Z z) (J z)) := by
  refine some_fp (R:=fun z q => highest (Z z) q ∧ Assignment.get q (J z)=true) u ?_
  intro f v a b
  exact (highest_fp (mem_FP_comp a u) b).and (FPPred.getBit b (j.comp a))

theorem readout_fp : readout∈FP := by
  have t := (at_fp pairFst_mem_FP UnaryFn.index).flag_mem_FP
  unfold readout
  apply bitwise_mem_FP (Shores.span_fp.comp (compiler false)).mem_FP t
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]

theorem top_fp : top∈FP := Flags.test_fp.ite_mem_FP readout_fp LiftAnswers.solve_fp
theorem stub_fp : stub∈FP := Carrier.address_fp id_mem_FP (constFn_mem_FP anchor)

def packet (v : W) := pack (pairSnd v) (top (pairFst v))
def solve (v : W) :=
  if validPacket (emit false (pairFst v)) (pairSnd v) (packet v) then packet v else []
theorem fast_solve : solve∈FP := by
  have h := mem_FP_comp pairFst_mem_FP top_fp
  have o : packet∈FP := Positive.pack_fp pairSnd_mem_FP h
  exact (Positive.valid_fp (mem_FP_comp pairFst_mem_FP (compiler false)) pairSnd_mem_FP o).ite_mem_FP
    o (constFn_mem_FP [])

theorem result (z a : W) (d : Bool) :
    let x := emit d z
    (solve (pair z a)=[] ↔ ¬Positive.yes x a) ∧
    (Positive.yes x a → exhaustive x a (solve (pair z a))) := by
  have e : validPacket (emit false z) a (pack a (top z)) ↔ Positive.yes (emit d z) a :=
    (Iff.intro (fun t => (Positive.projection _ _).mp ⟨_,t⟩)
      (fun t => (all_by_max (best_all false z) t).1)).trans (bound_both z a d)
  simp only [solve,packet,pairFst_pair,pairSnd_pair]
  split
  · rename_i h
    exact ⟨iff_of_false (Positive.Lap.nonempty h) (not_not.mpr (e.mp h)),
      fun v => all_by_max (best_all _ _) v⟩
  rename_i h
  have n := mt e.mpr h
  exact ⟨iff_of_true rfl n,fun v => (n v).elim⟩
end
end KnotRoundTrip.Next.Latch
