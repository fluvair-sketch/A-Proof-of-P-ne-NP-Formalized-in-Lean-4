import OwnMenuWin

/-! Same length and same source state across all free continuations.
The second test and the previous terminal lock are retained together. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (q : (machine A).toTM.Q)
  {T L : ℕ → ℕ} {x : Qualified A} {τ B s : ℕ}

def nodeKey (x : Qualified A) (s : ℕ) (dir : Bool) :=
  Coast.Native.query (packet A x).D (packet A x).w s (metaAt A q)
    (addr j dir) (ink ((family A).packet x) dir)

theorem key_eq (x : Qualified A) (s : ℕ) (dir : Bool) :
    key A x.val s q dir=nodeKey A q x s dir := by
  rw [key,Shore.time_level]
  rfl

structure Entry (x : Qualified A) (τ s B : ℕ) : Prop where
  endLock : Contest.Lock A x τ B
  before : s+5≤τ
  padding : 0<x.val
  signed : Author.emits A q
  outside : excluded A x.val
  raw : Authorize A q x.val s B

theorem Entry.time {A : TM j} {q : (machine A).toTM.Q} {x : Qualified A}
    (h : Entry A q x τ s B) : s<(packet A x).d :=
  (Nat.le_trans (Nat.le_add_right ..) h.before).trans_lt h.endLock.time.2

theorem accepted (h : Entry A q x τ s B)
    (C : RawCircuit) (valid : candidate (packet A x) C)
    (low : Contest.penalty (length A x) C.encode.length≤B) :
    ∀ dir, Binary.observe C (nodeKey A q x s dir)=true := by
  have ok : candidate (Select.packet A x.val) C := by
    rw [←Contest.compatible A x.val (x:=x) rfl]
    exact valid
  intro dir
  rw [←key_eq]
  exact grant A q h.signed h.raw C ok low dir

def Common (T L : ℕ → ℕ) :=
  ∃ N, ∀ n≥N, n/2≤spare A T (pin q.val) n ∧
    ∀ y : Bits, y.length=spare A T (pin q.val) n →
    ∃ x : Qualified A, (family A).packet x=inputAt A T (pin q.val) n y ∧ length A x=n ∧
      Entry A q x (Contest.elapsed A T n-5) (moment A T n) (L n)

theorem gather (norm : Reset.marked A) (safe : Publish.Safe A) (src : Captures A q)
    (emit : Author.emits A q) (run : Pace.Exact (question L) A T)
    (gentle : Growth.modest T) (cube : ∃ N, ∀ n≥N, n^3≤L n) : Common A q T L := by
  obtain ⟨J,large⟩ := cube
  obtain ⟨H,make⟩ := Qualify.wide A
  obtain ⟨N,fill⟩ := free A T gentle (max H 1) (pin q.val)
  obtain ⟨M,finish⟩ := Contest.lock A norm
  obtain ⟨P,fast⟩ := gentle
  refine ⟨max (max J N) (max P M),fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨j0,n0⟩ := max_le_iff.mp a
  obtain ⟨p0,m0⟩ := max_le_iff.mp b
  obtain ⟨room,small,cost,get⟩ := fill n n0
  refine ⟨room,fun y width => ?_⟩
  obtain ⟨len,d,high,eq,stamp⟩ := get y width
  obtain ⟨enough,big⟩ := max_le_iff.mp high
  have size := (congrArg List.length eq).trans len
  have paid : (Shore.page A d).length^3≤L (Shore.page A d).length := by
    rw [size];exact large n j0
  have pos := positive A run (Shore.page A d)
  rw [size] at pos
  have tick := stamp_eq A T size pos
  have m := mark A q T eq small cost size
  have ok := win A q safe src run big paid stamp m tick
  obtain ⟨f,r,h,good⟩ := ok.outcome.official
  have speed : T (Shore.page A d).length≤2^((Shore.page A d).length/128) := by
    rw [size];exact fast _ p0
  have real := make d enough _ f speed r h good
  let x : Qualified A := ⟨d,real⟩
  have w : length A x=n := size
  have ticket := finish x (T (Shore.page A d).length) (L (Shore.page A d).length)
    (m0.trans_eq w.symm) stamp ok.outcome
  change Contest.Lock A x (Contest.last A d (T (Shore.page A d).length)-5) _ at ticket
  have g := ok.clock
  have r0 := ok.all
  rw [Contest.elapsed_eq A T size,size] at ticket g
  rw [size] at r0
  exact ⟨x,eq,w,ticket,by omega,big,emit,ok.none,r0⟩

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.accepted
#print axioms CoastlineQ.Own.Menu.gather
