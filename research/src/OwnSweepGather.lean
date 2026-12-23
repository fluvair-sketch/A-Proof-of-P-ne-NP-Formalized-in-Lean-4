import OwnSweepWin

/-! Keep both the old common writer and the quantified rewind on
one source machine and one family of real pages. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant
open scoped Classical
noncomputable section

variable {j n B : ℕ} (A : TM j) (q u v : (machine A).toTM.Q)
    {T L : ℕ → ℕ}

structure Entry (x : Qualified A) (T : ℕ → ℕ) (n B : ℕ) : Prop where
  size : length A x=n
  author : Menu.Entry A q x (Contest.elapsed A T n-5) (Menu.moment A T n) B
  line : span j (T n)≤zeroAt A T n
  genuine : Track A v x.val (zeroAt A T n) (span j (T n))
  raw : KeptAll A u x.val (zeroAt A T n) (span j (T n)) B

theorem time {x : Qualified A} (e : Entry A q u v x T n B) :
    zeroAt A T n<(packet A x).d := (Nat.sub_le ..).trans_lt e.author.time

def Common (T L : ℕ → ℕ) :=
  ∃ N, ∀ n≥N, 3*n/4≤spare A T (Menu.pin q.val) u.val n ∧
    ∀ y : Bits, y.length=spare A T (Menu.pin q.val) u.val n →
    ∃ x : Qualified A, (family A).packet x=inputAt A T (Menu.pin q.val) u.val n y ∧
      Entry A q u v x T n (L n)

theorem gather (basis : Basis A q u v T L)
    (cube : ∃ N, ∀ n≥N, n^3≤L n) : Common A q u v T L := by
  obtain ⟨J,large⟩ := cube
  obtain ⟨H,make⟩ := Qualify.wide A
  obtain ⟨N,fill⟩ := free A T basis.gentle (max H 1) (Menu.pin q.val) u.val
  obtain ⟨M,finish⟩ := Contest.lock A basis.norm
  obtain ⟨P,fast⟩ := basis.gentle
  refine ⟨max (max J N) (max P M),fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨j0,n0⟩ := max_le_iff.mp a
  obtain ⟨p0,m0⟩ := max_le_iff.mp b
  have pos : 0<T n := by
    simpa only [List.length_replicate] using Menu.positive A basis.run (List.replicate n false)
  obtain ⟨room,small,cost,get⟩ := fill n n0 pos
  refine ⟨room,fun y width => ?_⟩
  obtain ⟨len,d,high,eq,stamp⟩ := get y width
  obtain ⟨enough,big⟩ := max_le_iff.mp high
  have size := (congrArg List.length eq).trans len
  have paid : (Shore.page A d).length^3≤L (Shore.page A d).length := by
    rw [size];exact large n j0
  have tick := Menu.stamp_eq A T size pos
  have m := Menu.mark A q T (y:=suffixBits A T u.val n y) eq small cost size
  have tag : Label A u d (terminal j (Menu.moment A T n)) (span j (T (Shore.page A d).length)) := by
    rw [size]
    exact ⟨_,_,_,_,word A T eq⟩
  have ok := win A q u v basis big paid stamp m tick tag
  obtain ⟨f,r,h,good⟩ := ok.signed.outcome.official
  have speed : T (Shore.page A d).length≤2^((Shore.page A d).length/128) := by
    rw [size];exact fast _ p0
  have real := make d enough _ f speed r h good
  let x : Qualified A := ⟨d,real⟩
  have w : length A x=n := size
  have ticket := finish x (T (Shore.page A d).length) (L (Shore.page A d).length)
    (m0.trans_eq w.symm) stamp ok.signed.outcome
  change Contest.Lock A x (Contest.last A d (T (Shore.page A d).length)-5) _ at ticket
  have g := ok.signed.clock
  rw [Contest.elapsed_eq A T size,size] at ticket g
  rw [size] at ok
  exact ⟨x,eq,w,⟨ticket,by omega,big,basis.signed,ok.signed.none,ok.signed.all⟩,
    ok.line,ok.genuine,ok.authorized⟩

theorem trueWriter {x : Qualified A} (basis : Basis A q u v T L) (e : Entry A q u v x T n B)
    {r : (machine A).toTM.Q} (neg : Menu.Zeros A r) :
    ∃ z, Menu.Real A r x (Menu.moment A T n) z := by
  obtain ⟨f,run,stop,_,yes,no⟩ := basis.run (Shore.page A x.val)
  have pos := Menu.positive A basis.run (Shore.page A x.val)
  have outside : Shore.page A x.val∉question L := by
    intro sol
    obtain ⟨z,path,_,evt⟩ := basis.src x.val _ e.author.padding pos f run stop (yes sol)
    exact e.author.outside _ z path evt.1
  obtain ⟨z,path,ctrl,work,command,y,step,zero⟩ :=
    neg x.val _ e.author.padding pos f run stop (no outside)
  have home : z.output.head=1 := congrArg Coast.Native.Meta.outHead ctrl
  have out := RealOutput.page A x.val path (TM.state_ne_qhalt_of_step step)
  have len : (Shore.page A x.val).length=n := e.size
  have clock := Menu.stamp_eq A T len (by rw [←len];exact pos)
  rw [clock] at path
  exact ⟨z,path,ctrl,work,by rw [Tape.read,home];exact out,command,y,step,zero⟩

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.gather
#print axioms CoastlineQ.Own.Sweep.trueWriter
