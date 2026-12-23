import FWThree
import FWShoreRepair
import FWShoreAllocation

/-! Bind the three diagnostics to the original activated row.  The chosen
    allocation is a valid invoice for that history.  It does not constrain
    the internal computation of the public decider. -/
namespace FinalWeave.Three
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open FinalWeave.ShoreGuard
open Pairs (Input)
open PNP.Replay (Slot Run)
open PNP.ArithmeticTransfer (Joint)
open PNP.Weaving (Supply)
open _root_.Weave.OddCube (Corner origin)
open BarrierRoundTrip
open scoped Classical
noncomputable section
variable {j l u : ℕ} {A : TM j} {s : Supply} {g : Bits → Bits} {d : Gate}

def side : Corner := (false,true,false)
def testPt : Corner := (false,false,true)
def tag0 {E : ℕ} (_ : Input E) : Input 0 := fun _ => false

def ExactGate (g : Bits → Bits) (d : Gate) :=
  Thread.Public d ∧ ∀ x, Plain.sound x (g x) (d x) ∧ Plain.price x (g x) (d x)<3

def marked (w : Joint s u) (a : Corner ↪ Slot (3*u)) (d : Gate) :=
  let e := Mask.enumeration (3*u)
  let x := e.symm (a origin)
  let y := e.symm (a testPt)
  let v := Mask.pin (a origin) + Mask.pin (a side)
  Paid.signal w.toBook.first v=0 ∧
    Mask.Corner w.toBook tag0 e x y v ∧ Mask.value e d x y v=1

def exactPrice (w : Joint s u) :=
  0<2^(3*u)-2 ∧ ∀ q, w.precise q ∧ w.charge q=q*2^(3*u) ∧
    w.first.price q=q*(2^(3*u)-2) ∧ w.second.price q=q*2

theorem hit_origin (s : Supply) (built : ∀ x, Thread.Built x (g x))
    (cheap : ExactGate g d) (pos : 0<u) (a : Corner ↪ Slot (3*u)) (r : Run (3*u)) :
    ∃ w : Joint s u, w.run=r ∧ exactPrice w ∧ marked w a d := by
  have oi : a origin ≠ a side := a.injective.ne (by decide)
  have yo : a testPt ≠ a origin := a.injective.ne (by decide)
  have yi : a testPt ≠ a side := a.injective.ne (by decide)
  obtain ⟨w,h,zero,room,price⟩ := Allocate.fixed_price (s:=s) pos r _ _ oi
  let e := Mask.enumeration (3*u)
  let x := e.symm (a origin)
  let y := e.symm (a testPt)
  let v := Mask.pin (a origin) + Mask.pin (a side)
  have even : Mask.mass v=0 := by
    simpa [Mask.label,Mask.pair,x,v] using Mask.pairs_ok e x (e.symm (a side))
  have c : Mask.Corner w.toBook tag0 e x y v :=
    ⟨rfl,even,.inl zero,by simp [v,x,Mask.pin,oi],by simp [v,y,Mask.pin,yo,yi]⟩
  have low : Angle.charge g d x<3 := (cheap.2 _).2
  have on := (Mask.diagnostic c built (fun z => (cheap.2 z).1)).2.2.2 low
  exact ⟨w,h,⟨room,price⟩,zero,c,on⟩

/-- Two independent implementations. The first may expand the reference
    trace in one pass. The second may start at INIT and add labels until
    closure without retaining the exact trace as a syntactic requirement. -/
def attempt (A : TM j) (l : ℕ) :=
  let P := Select.packet A l
  (∃ e, affordable A l e ∧ checked A l e) ∨
  (∃ e, priced A l e ∧ repair P (joins P e))

theorem accept_attempt (start : safe (Select.packet A l) ∅) (ok : attempt A l) :
    Shore.page A l ∈ Shore.Q := by
  rcases ok with ⟨e,a,b⟩|⟨e,a,b⟩
  · exact small_code a b
  exact complete_repairs start a b

def blocked (A : TM j) (l : ℕ) :=
  let P := Select.packet A l
  (∀ e, affordable A l e → obstructionAt P e (traceSet P)) ∧
  (∀ e, priced A l e → ∃ S ⊆ joins P e, S.Nonempty ∧ critical P S ∧
      ∀ p ∈ S, let prev := S.erase p
      safe P prev ∧ (conflict P prev p.1 p.2 ∨ conflict P prev p.2 p.1))

theorem actual_block (own : Shore.real A l) : blocked A l :=
  ⟨fun _ fee => every_cheap_fails (Shore.no own) fee,fun _ fee => core_at_price own fee⟩

/-- These are simultaneous facts, with no isolation or factorization
    assumption on the gate.  The two indices in the mask and the other
    comparison point are three of the same eight marked positions. -/
def scene (s : Supply) (N : ℕ) (d : Gate) (A : TM j) (l : ℕ) :=
  let p := Shore.page A l
  Shore.real A l ∧
    ∃ (u n : ℕ) (R : Bits → Bits) (c : Bits) (P : Pairs p n)
        (f : Slot (3*u) → Input n) (a : Corner ↪ Slot (3*u)) (w : Joint s u),
      N≤u ∧ 0<u ∧ R∈FP ∧ Press.SourceTest R ∧ c.length≤p.length^3 ∧
      Function.Injective f ∧ Press.twist P (R (Complexity.pair p c)) f a ∧
      w.run=Press.replay s P (R (Complexity.pair p c)) f {a origin} false ∧
      w.run.Zhat-w.run.F=Press.mask {a origin} ∧ exactPrice w ∧ marked w a d ∧
      ∀ i h, i≠h → Substitute.alternate P f a R c i h

set_option maxHeartbeats 2100000 in
theorem simultaneous (s : Supply) (N : ℕ) (built : ∀ x, Thread.Built x (g x))
    (cheap : ExactGate g d) :
    ∃ (j : ℕ) (A : TM j) (l : ℕ), scene s N d A l ∧ blocked A l := by
  obtain ⟨j,A,l,u,n,R,c,own,high,pos,fp,src,short,P,f,a,w,inj,tw,run,_⟩ :=
    Upstream.actual s N
  let p := Shore.page A l
  let z := R (Complexity.pair p c)
  have valid : p∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own A l
  have no : ¬Crossing.Full p c :=
    fun full => Shore.no own ((Shore.original p).mpr ⟨valid,c,short,full.2⟩)
  have sat : z∈SAT.language := (Press.source_iff src valid).mpr no
  obtain ⟨w',same,price,mark⟩ := hit_origin s built cheap pos a w.run
  have ri := same.trans run
  have total : w'.run.Zhat-w'.run.F=Press.mask {a origin} := by
    rw [ri,Press.run_total,Press.observed s P z f {a origin} false inj sat]
  exact ⟨j,A,l,⟨own,u,n,R,c,P,f,a,w',high,pos,fp,src,short,inj,tw,ri,total,price,mark,
    fun i h ne => (Substitute.meaning P f a src valid inj i h ne).mpr no⟩,actual_block own⟩

/-- The exact scope of the unresolved existence claim. Merely having a
    scene does not construct the required list of labels. -/
def bridge :=
  ∀ (s : Supply) (g : Bits → Bits) (d : Gate), g∈FP →
    (∀ x, Thread.Built x (g x)) → ExactGate g d →
    ∃ (j : ℕ) (A : TM j) (l : ℕ), scene s 1 d A l ∧ attempt A l

theorem strength : bridge ↔ Complexity.P ≠ Complexity.NP := by
  constructor
  · intro solve eq
    obtain ⟨s⟩ := PNP.ArithmeticTransfer.supply_of_collapse eq
    obtain ⟨g,fp,b⟩ := Thread.build
    obtain ⟨d,fast,price⟩ := (Plain.precise_iff fp b).mpr eq
    obtain ⟨j,A,l,h,c⟩ := solve s g d fp b ⟨fast,price⟩
    exact Shore.no h.1 (accept_attempt (natural h.1) c)
  exact fun sep s => (sep (CoastlineQ.Own.Source.supply ⟨s⟩)).elim

end
end FinalWeave.Three
#print axioms FinalWeave.Three.hit_origin
#print axioms FinalWeave.Three.accept_attempt
#print axioms FinalWeave.Three.actual_block
#print axioms FinalWeave.Three.simultaneous
#print axioms FinalWeave.Three.strength
