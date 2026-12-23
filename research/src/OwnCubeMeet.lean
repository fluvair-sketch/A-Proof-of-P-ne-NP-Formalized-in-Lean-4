import OwnCubeSquare
import OwnCubeFee
import OwnCubeImageNatural
import OwnCubeImageCells

/-! Choose the row from the *actual* saturated dialogue, then the
remaining seven times. In every minimal core the two omitted rows
can be used to pin an entire negative ring. Test its actual endpoint
codes in the same square as the old comparison. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube FinalWeave.Kernel
open Weave.OddCube Weave.Cauchy
open Port PNP.Replay
open scoped Classical
noncomputable section

variable {n E j k r h : ℕ} {A : TM j} {x : Qualified A} {b : Board E}
    {y : W} {D R a d : W → W} {T : Finset W} {S : List W} {U : ℕ → ℕ}
    {M : TM k} (e : Corner ↪ Slot E)

theorem sampled (page : Page A x b y) (wide : 5≤E) (audit : Crossing.contest R)
    (p : Dialogue Bool r h) (ok : Fits b Finset.univ p) (eq : 2^E=2^h*(r+1)) :
    ∃ e : Corner ↪ Slot E, Fold.Extraction b R p e Weave.OddCube.origin ∧ Image.Can b e := by
  obtain ⟨e₀,f⟩ := Fold.extract b (by omega) page.pivot audit p ok eq
  let k := Weave.OddCube.origin
  obtain ⟨e,atK,real⟩ := Paint.around A x b page.actual wide page.ample (e₀ k)
  have same : p.call b.base=b.row (e k) := f.same.trans (congrArg b.row atK.symm)
  obtain ⟨q,joint,legal,_⟩ := f.corrected
  have mat := Fold.blind b e k ok same
  have bit := b.single (e k)
  refine ⟨e,⟨same,⟨bit.2.1,bit.2.2.1⟩,Fold.initial b e,Fold.fresh b e k page.pivot audit,
    mat,mat.trans (Fold.toggle_one b e k page.pivot.base),?_,f.missing,
    ⟨q,joint,legal,Fold.corrected b e k page.pivot audit joint⟩,
    fun _ core => Fold.on_core b page.pivot core audit e k,?_⟩,real⟩
  · rw [mat]
    exact Fold.loses b e k page.pivot.base
  intro w a d u g
  exact (Fold.ring_trace b e k page.pivot.base u g).trans mat.symm

local notation "o" => Weave.OddCube.origin

def SquareRing (b : Board E) (e : Corner ↪ Slot E) (y : W) (a d : W → W)
    (u : Feedback.Native.Ring (Shore.width b.page) a d) :=
  u.failures={b.row (e o),y} ∧ Twist u ∧
    ∀ i : Fin u.n, ∃ g : Fin (Shore.width b.page) → Bool,
      Locked b.page (b.row (e o)) y a d u g i ∧
      Exchange b e y (Orient.code u g i true) (Orient.code u g i false) ∧
      Orient.code u g i true≠Orient.code u g i false ∧
      (∀ v, demand b.page (Orient.code u g i true) v ↔ demand b.page (b.codes (e o)).encode v) ∧
      (∀ v, demand b.page (Orient.code u g i false) v ↔ demand b.page b.base v)

theorem same_square (side : Middle b y) (audit : Crossing.contest R)
    (face : PairFace b.page T (b.row (e o)) y S)
    (good : Orient.Strong b.page S a d) (u : Feedback.Native.Ring (Shore.width b.page) a d) :
    SquareRing b e y a d u := by
  refine ⟨face.support good u,twist u,fun i => ?_⟩
  obtain ⟨g,lock⟩ := face.lock u i good
  have same := Locked.all_rows u g i lock b.valid (main_row b _) side.extra
  exact ⟨g,lock,exchange b e side audit lock.lbad lock.rbad,
    (Locked.incompatible u g i lock b.valid).2.1,same⟩

theorem faceFor (side : Middle b y) (core : Core b.page T) :
    PairFace b.page T (b.row (e o)) y (rest T (b.row (e o)) y) :=
  pairFace core (member.mpr (compulsory (main_row b _)))
    (member.mpr (compulsory side.extra)) (side.outside _)

open Inspect in
def LongRing (b : Board E) (e : Corner ↪ Slot E) (y : W) (D R : W → W)
    (M : TM k) (U : ℕ → ℕ) (J : ℕ) (T : Finset W) :=
  let S := rest T (b.row (e o)) y
  let a := lastOffer D b.page S
  let d := defend R b.page
  S.length+2=T.card ∧ 2^E≤S.length ∧ Orient.Strong b.page S a d ∧
  ∃ u : Feedback.Native.Ring (Shore.width b.page) a d,
    SquareRing b e y a d u ∧ ∀ i : Fin u.n,
      let j := (u.steps i).1.val
      let cost := Inspect.entry b.page S j
      b.page.length^3<cost ∧ b.page.length^4<J^3*cost ∧
      ∀ v∈[word (u.first i),word (u.second i)],
        Visited M D U b.page S v j ∧ cost≤(pack b.page (S++[v])).length ∧
        cost<U (pack b.page (S++[v])).length

set_option maxHeartbeats 850000 in
open Inspect in
theorem long_ring {J : ℕ} {b : Board (3*n)} (e : Corner ↪ Slot (3*n))
    (page : Page A x b y) (pos : 0<J) (high : 100*J≤n) (size : b.page.length=J*2^n)
    (fav : Prefers D) (audit : Crossing.contest R) (run : M.ComputesInTime D U)
    (core : Core b.page T) : LongRing b e y D R M U J T := by
  let S := rest T (b.row (e o)) y
  have f := faceFor e page.pivot core
  have large := rest_big page core f.left f.right f.apart
  have strong := lastStrong f b.valid page.qualified fav audit
  obtain ⟨u⟩ := Feedback.Native.ring (PairFace.legal b.valid page.qualified audit strong)
  refine ⟨rest_count core f.left f.right f.apart,large,strong,u,
    same_square e page.pivot audit f strong u,fun i => ?_⟩
  have p := Inspect.later (b:=b) pos high size S large (u.steps i).1.val
  obtain ⟨m,w⟩ := Inspect.paid run f.typed u i
  refine ⟨p.1,p.2,fun v either => ?_⟩
  rcases List.mem_cons.mp either with rfl|h
  · exact ⟨m,end_of_list f.typed (nbits _) _,Inspect.price m⟩
  rw [List.mem_singleton.mp h]
  exact ⟨w,end_of_list f.typed (nbits _) _,Inspect.price w⟩

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.sampled
#print axioms CoastlineQ.Own.Cube.same_square
#print axioms CoastlineQ.Own.Cube.long_ring
