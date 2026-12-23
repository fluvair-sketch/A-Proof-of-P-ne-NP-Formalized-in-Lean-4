import SeamTen

/-! One coordinate permutation for the whole pair of matrices.
It acts only on the middle word and keeps both exterior probes
literally unchanged. All ten tested coordinates are fixed. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

open BarrierRoundTrip.Positive.Lap (ledger solved mask)
open Shores (span)
open PNP.Replay (Slot)
def reindex (G : Graph) (z : W) (n : ℕ) (a : W) :=
  a.take n ++ (perm G z ((a.drop n).take n) ++ (a.drop n).drop n)

theorem acts {n : ℕ} {a b c : W} (l : a.length=n) (p : b.length=n) :
    reindex G z n (a++(b++c))=a++(perm G z b++c) := by
  have h : (a++(b++c)).drop n=b++c := by rw [←l,List.drop_left]
  have t : (a++(b++c)).take n=a := by rw [←l,List.take_left]
  rw [reindex,t,h,←p,List.take_left,List.drop_left]

theorem complete (G : Graph) (z : W) {n : ℕ} {w : W} (h : w.length=3*n) :
    (reindex G z n w).length=3*n ∧ reindex G z n (reindex G z n w)=w := by
  let a := w.take n
  let b := (w.drop n).take n
  let c := (w.drop n).drop n
  have p : a.length=n := by simp only [a,List.length_take,h];omega
  have q : b.length=n := by simp only [b,List.length_take,List.length_drop,h];omega
  have t : w=a++(b++c) := by rw [show b++c=w.drop n from List.take_append_drop _ _];exact
    (List.take_append_drop _ _).symm
  rw [t] at h ⊢
  rw [acts p q,acts p ((same_size _ _ _).trans q),undo G z b]
  rw [List.length_append,List.length_append,same_size]
  rw [List.length_append,List.length_append] at h
  exact ⟨h,rfl⟩

def route (u : W) := reindex (Flags.graph (pairFst u)) (pairFst u)
  (span (emit false (pairFst u))) (pairSnd u)
theorem fast_route : route∈FP := by
  have n := Shores.span_fp.comp (mem_FP_comp pairFst_mem_FP (fast false))
  have r := drop_mem_FP pairSnd_mem_FP n
  have b := perm_fp pairFst_mem_FP (take_mem_FP r n)
  exact Cobham.appendFn_mem_FP (take_mem_FP pairSnd_mem_FP n)
    (Cobham.appendFn_mem_FP b (drop_mem_FP r n))

theorem fixed_ten (w : W) (i : ℕ) (h : i<w.length+2) :
    let z := board w
    let x := emit false z
    let y := emit true z
    route (pair z (Positive.Lap.ticket x (name z i)))=Positive.Lap.ticket y (name z i) := by
  let z := board w
  have p : ThreeSAT.Witness (emit false z) (Spot.Ordered.sample z i) := by
    rw [entry];exact tickets _ _ h
  have l : (name z i).length=span (emit false z) := (Shape.accepted p).1
  have a : perm (Flags.graph z) z (name z i)=name z i :=
    untouched _ _ (by rw [name,Shape.decoded,Spot.Ordered.high_all])
  dsimp only
  rw [route,pairFst_pair,pairSnd_pair,Positive.Lap.ticket,acts (Positive.Lap.width _) l,a,
      Positive.Lap.ticket]
  simp only [Positive.Lap.probe,same true,z]

end
end KnotRoundTrip.Next.Seam
