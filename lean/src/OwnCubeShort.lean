import OwnCubeCompact
import OwnCubeMeet

/-! One compressed request for each challenge, one canonical
representative for each fault, one and the same feedback map for
all minimal cores, and the exact location of all query reads. -/
namespace CoastlineQ.Own.Cube.Implicit
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Weave.OddCube
open Port PNP.Replay
open scoped Classical
noncomputable section

variable {E k t : ℕ} {M : TM k} {U : ℕ → ℕ} {p l y : W}
    {F R B : W → W} {b : Board E} (e : Corner ↪ Slot E)

def Program (B F : W → W) :=
  ∀ p x y v, B (request p x y v)=chooseBy F p x y v

def ShortTime (M : TM k) (B : W → W) (U : ℕ → ℕ) (p l y : W) :=
  let q := request p l y l
  q.length=72*p.length+171 ∧ q.length<p.length^3 ∧
  ∃ t≤U q.length, ∃ f, M.reachesIn t (M.initCfg q) f ∧ M.halted f ∧ f.output.HasOutput (B q) ∧
    ∀ i : Fin (Shore.width p), location p i.val≤q.length ∧
      ∃ s<t, ∃ u, M.reachesIn s (M.initCfg q) u ∧ u.state≠M.qhalt ∧
        u.input.head=location p i.val ∧ u.input.head≤s

theorem during (run : M.ComputesInTime B U) (right : Program B F)
    (h : F (pair p y)≠F (pair p l))
    (valid : p∈Shore.dom) (big : 12≤p.length)
    (lx : l.length=Shore.width p) (ly : y.length=Shore.width p) :
    ShortTime M B U p l y := by
  have pos : 0<Shore.width p := by rw [Crossing.dim valid,Coast.Native.trialBitLength];omega
  obtain ⟨f,t,cap,path,stop,out⟩ := run (request p l y l)
  have pay := reads run right h lx ly path stop out
  exact ⟨size valid lx ly lx,(address valid lx ly ⟨0,pos⟩ big).2,t,cap,f,path,stop,out,
    fun i => ⟨(address valid lx ly i big).1,pay i⟩⟩

local notation "o" => Weave.OddCube.origin

def ShortRing (b : Board E) (e : Corner ↪ Slot E) (y : W) (F B R : W → W)
    (M : TM k) (U : ℕ → ℕ) :=
  let l := b.row (e o)
  let a := chooseBy F b.page l y
  let d := defend R b.page
  ShortTime M B U b.page l y ∧
  Exchange b e y (F (pair b.page l)) (F (pair b.page y)) ∧
  (∀ T, Core b.page T → Orient.Strong b.page (rest T l y) a d) ∧
  (∀ v, d (a v)=if v=l then y else l) ∧
  ∃ u : Feedback.Native.Ring (Shore.width b.page) a d,
    SquareRing b e y a d u ∧
    ∀ i : Fin u.n, ∃ g : Fin (Shore.width b.page) → Bool,
      Locked b.page l y a d u g i ∧
      Orient.code u g i true=F (pair b.page l) ∧ Orient.code u g i false=F (pair b.page y)

theorem short_ring (run : M.ComputesInTime B U) (right : Program B F) (correct : ForEach F)
    (side : Middle b y) (no : b.page∉Shore.Q) (big : 12≤b.page.length)
    (audit : Crossing.contest R) : ShortRing b e y F B R M U := by
  let l := b.row (e o)
  let a := chooseBy F b.page l y
  let d := defend R b.page
  have fl := main_row b (e o)
  have fy := side.extra
  have left := total correct fl
  have other := total correct fy
  have diff := side.outside (e o)
  have cheap := during run right (separate correct ⟨_,fl⟩ ⟨_,fy⟩ diff)
    b.valid big fl.2.1 fy.2.1
  have support := on_every_core correct b.valid no audit
    (member.mpr (compulsory fl)) (member.mpr (compulsory fy)) diff
  have target (v : W) : d (a v)=if v=l then y else l := by
    unfold a chooseBy d
    split
    · exact forced_answer b.valid audit other
    exact forced_answer b.valid audit left
  obtain ⟨T,core⟩ := minimal_core b no
  have sub := faceFor e side core
  have all := support T core
  obtain ⟨u⟩ := Feedback.Native.ring (PairFace.legal b.valid no audit all)
  refine ⟨cheap,exchange b e side audit left other,support,target,u,
    same_square e side audit sub all u,fun i => ?_⟩
  obtain ⟨g,lock⟩ := sub.lock u i all
  have rep (v : W) : a v=F (pair b.page (d (a v))) := by rw [target];rfl
  have rule (z : Bool) : Orient.code u g i z=F (pair b.page (d (Orient.code u g i z))) :=
    rep (word (Orient.source u g i z))
  have r := rule true
  have s := rule false
  have h : d (Orient.code u g i true)=l := lock.left
  have w : d (Orient.code u g i false)=y := lock.right
  rw [h] at r
  rw [w] at s
  exact ⟨g,lock,r,s⟩

end
end CoastlineQ.Own.Cube.Implicit
#print axioms CoastlineQ.Own.Cube.Implicit.short_ring
