import OrderPermutation

/-! One matrix permutation for both bills. The raw words are
left and right probes with exactly one intervening address. No
reordering of either external coordinate is allowed or necessary. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open PNP.Replay (Slot)
open Shores (span)
open scoped Classical
noncomputable section

def reindex (n : ℕ) (w : W) :=
  w.take n ++ (perm ((w.drop n).take n) ++ (w.drop n).drop n)
def reindexWord (u : W) :=
  reindex (span (code false (pairFst u))) (pairSnd u)

theorem reindex_fp : reindexWord∈FP := by
  have n := Shores.span_fp.comp (mem_FP_comp pairFst_mem_FP (quick false))
  have r := drop_mem_FP pairSnd_mem_FP n
  have b := mem_FP_comp (take_mem_FP r n) perm_fp
  have u := Cobham.appendFn_mem_FP (take_mem_FP pairSnd_mem_FP n)
    (Cobham.appendFn_mem_FP b (drop_mem_FP r n))
  exact u

theorem acts {n : ℕ} {a b c : W} (l : a.length=n) (p : b.length=n) :
    reindex n (a++(b++c))=a++(perm b++c) := by
  have h : (a++(b++c)).drop n=b++c := by rw [←l,List.drop_left]
  have t : (a++(b++c)).take n=a := by rw [←l,List.take_left]
  rw [reindex,t,h,←p,List.take_left,List.drop_left]

theorem complete {n : ℕ} {w : W} (h : w.length=3*n) :
    (reindex n w).length=3*n ∧ reindex n (reindex n w)=w := by
  let a := w.take n
  let b := (w.drop n).take n
  let c := (w.drop n).drop n
  have p : a.length=n := by simp only [a,List.length_take,h];omega
  have q : b.length=n := by simp only [b,List.length_take,List.length_drop,h];omega
  have t : w=a++(b++c) := by rw [show b++c=w.drop n from List.take_append_drop _ _];exact
    (List.take_append_drop _ _).symm
  rw [t] at h ⊢
  rw [acts p q,acts p ((length_perm _).trans q),invol b]
  rw [List.length_append,List.length_append,length_perm]
  rw [List.length_append,List.length_append] at h
  exact ⟨h,rfl⟩

abbrev dim (d : Bool) (z : W) := span (code d z)
abbrev pos (d : Bool) (z : W) := Slot (3*dim d z)
theorem equalWidth (d e : Bool) (z : W) : dim d z=dim e z := by
  simp only [dim,span,len]

theorem dest (d : Bool) (z : W) (i : pos d z) :
    ∃ j : pos (!d) z, Positive.Lap.word j=reindex (dim d z) (Positive.Lap.word i) := by
  apply Positive.Lap.onto
  exact (complete (show (Positive.Lap.word i).length=3*dim d z from List.length_ofFn)).1.trans
    (congrArg (3*·) (equalWidth _ _ _))

def indexAt (d : Bool) (z : W) (i : pos d z) : pos (!d) z := (dest d z i).choose
theorem event (d : Bool) (z : W) (i : pos d z) :
    Positive.Lap.word (indexAt d z i)=reindex (dim d z) (Positive.Lap.word i) :=
  (dest d z i).choose_spec

def basis (z : W) : pos false z ≃ pos true z where
  toFun := indexAt false z
  invFun := indexAt true z
  left_inv := by
    intro i;apply Positive.Lap.word_inj
    rw [event,event,equalWidth true false z]
    exact (complete List.length_ofFn).2
  right_inv := by
    intro i;apply Positive.Lap.word_inj
    rw [event,event,equalWidth false true z]
    exact (complete List.length_ofFn).2

theorem named (d : Bool) (z : W) {b : W} (l : b.length=dim d z) :
    reindex (dim d z) (Positive.Lap.ticket (code d z) b)=
      Positive.Lap.ticket (code (!d) z) (perm b) := by
  rw [Positive.Lap.ticket,acts (n:=dim d z) (Positive.Lap.width _) l,Positive.Lap.ticket]
  simp only [Positive.Lap.probe,len]

end
end KnotRoundTrip.Next.Spot.Ordered
