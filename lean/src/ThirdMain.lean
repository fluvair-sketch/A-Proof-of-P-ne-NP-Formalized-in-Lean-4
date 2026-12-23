import ThirdExit
import ThirdMissing
import ThirdLeak
import ThirdNativeTest
import ThirdArc
import ThirdExtra
import ThirdScan

/-! Same packet, same emitted raw code, same step on the panel made
from that code. Link is the explicit interface to an external packet
worker. It is not an assertion that one of the example machines is a
correct Q-decider or that the historical diagonal has been proved here. -/
namespace CoastlineQ.Bridge
open Complexity Complexity.TM Complexity.CircuitCode
open Elevator.Third CoastlineQ.NativeJoin
open KnotRoundTrip.Next.Coast.Native (Meta Trial testTrialBits trialBitLength
  invariantOfCode decodeTrialBits)
open scoped Classical
noncomputable section

variable {dom body : Language} {width : Bits → ℕ} {q : Polynomial ℕ} {f : Bits → Bits}
  {D : TMDesc} {w d : ℕ} {start : Cfg 1 D.toTM.Q} {state : ℕ → Option D.toTM.Q}
  {p : Bits} {C : RawCircuit} {h g : ℕ} {on : Stage D.toTM.Q}
  {n j : ℕ} {M : TM n}

/-- A comparison of the external worker with the native test on
this packet only. No positive instance or guard is hypothesized. -/
structure Link (dom body : Language) (width : Bits → ℕ) (p : Bits)
    (D : TMDesc) (w d : ℕ) (start : Cfg 1 D.toTM.Q) (state : ℕ → Option D.toTM.Q) : Prop where
  legal : p∈dom
  size : width p=trialBitLength 2 w
  row : ∀ G : RawCircuit, G.encode.length≤p.length^3 → ∀ r : Bits, r.length=width p →
    (pair (pair p G.encode) r∈body ↔
     testTrialBits D.toTM start d w state (invariantOfCode (k:=2) D w G) r=true)

/-- If the exact two missing source checks can be supplied, the
compiler outputs the original short code, not a code for a larger
derived board. No assumption about caching or about an early exit. -/
theorem produce (link : Link dom body width p D w d start state)
    (layout : Layout D w C h g on)
    (core : Source D.toTM start d (arm D w C h) on)
    (budget : C.encode.length+81*w+6*C.length+h+g+108≤p.length^3) :
    let code := (finish C w h g).encode
    RawCircuit.decode? code=some (finish C w h g) ∧
    code.length≤p.length^3 ∧ (∀ r : Bits, r.length=width p → pair (pair p code) r∈body) ∧
    Original dom width body p := by
  intro code
  obtain ⟨parse,l,test⟩ := guard _ _ _ _ _ _ _ _ state p layout core budget
  have all (r : Bits) (u : r.length=width p) : pair (pair p code) r∈body :=
    (link.row _ l r u).mpr (test r (u.trans link.size))
  exact ⟨parse,l,all,link.legal,code,l,all⟩

def fault (D : TMDesc) (w d : ℕ) (start : Cfg 1 D.toTM.Q) (state : ℕ → Option D.toTM.Q)
    (C : RawCircuit) (h : ℕ) (on : Stage D.toTM.Q) (r : Bits) :=
  ∃ z : Trial 2 D.toTM.Q, decodeTrialBits w state r=some z ∧
    leak D.toTM start d (arm D w C h) on z

theorem exact_failure (link : Link dom body width p D w d start state)
    (layout : Layout D w C h g on)
    (core : Core D.toTM start d (arm D w C h) on)
    (budget : C.encode.length+81*w+6*C.length+h+g+108≤p.length^3)
    (r : Bits) (l : r.length=width p) :
    pair (pair p (finish C w h g).encode) r∉body ↔ fault D w d start state C h on r := by
  have b : (finish C w h g).encode.length≤p.length^3 := by rw [cost];exact budget
  rw [link.row _ b r l,computes _ _ _ _ _ _ layout,testTrialBits,fault]
  cases e : decodeTrialBits (k:=2) w state r with
  | none => simp
  | some z =>
    simp only [Option.some.injEq]
    constructor
    · intro bad;exact ⟨z,rfl,(precise core z).mp bad⟩
    · rintro ⟨z',eq,h⟩
      subst z'
      exact (precise core z).mpr h

/-- The exact physical implication. Clearing the last legal
opposition on the emitted candidate produces a failed native KEEP,
not a successful guard. Conversely a failed row forces the crossing. -/
theorem crossing (rules : Cross.Rows dom body width q) (red : CorrectReduction bodyᶜ q f)
    (link : Link dom body width p D w d start state)
    (layout : Layout D w C h g on)
    (core : Core D.toTM start d (arm D w C h) on)
    (budget : C.encode.length+81*w+6*C.length+h+g+108≤p.length^3)
    (ev : Wide.event M (panel f p (finish C w h g).encode) j) :
    Cross.clears M (panel f p (finish C w h g).encode) j ↔
      ∃ r : Bits, r.length=width p ∧ fault D w d start state C h on r := by
  rw [(Cross.same_code rules red link.legal ev).2]
  exact exists_congr fun r => and_congr_right fun l => exact_failure link layout core budget r l

theorem closed_slices (rules : Cross.Rows dom body width q) (red : CorrectReduction bodyᶜ q f)
    (link : Link dom body width p D w d start state)
    (layout : Layout D w C h g on)
    (core : Core D.toTM start d (arm D w C h) on)
    (budget : C.encode.length+81*w+6*C.length+h+g+108≤p.length^3) :
    (∀ b, Slices.holds (panel f p (finish C w h g).encode) b) ↔
      ¬∃ r : Bits, r.length=width p ∧ fault D w d start state C h on r := by
  rw [←Slices.paidRows rules red link.legal]
  constructor
  · rintro ok ⟨r,l,e⟩
    exact (exact_failure link layout core budget r l).mpr e (ok r l)
  · intro no r l
    exact Classical.byContradiction fun bad =>
      no ⟨r,l,(exact_failure link layout core budget r l).mp bad⟩

/-- Only one selected machine and one packet are needed. The user
proposed deriving a witness from crossing. It suffices to derive
the *upstream* source, common layout and budget from that premise. -/
theorem contradiction (rules : Cross.Rows dom body width q) (red : CorrectReduction bodyᶜ q f)
    (link : Link dom body width p D w d start state)
    (all : Cross.allCleared M f p)
    (layout : Layout D w C h g on)
    (source : Source D.toTM start d (arm D w C h) on)
    (budget : C.encode.length+81*w+6*C.length+h+g+108≤p.length^3) : False := by
  obtain ⟨_,l,passed,_⟩ := produce link layout source budget
  obtain ⟨_,clear,_⟩ := all _ l
  obtain ⟨r,len,bad⟩ := (Cross.same_code rules red link.legal clear.1).2.mp clear
  exact bad (passed r len)

end
end CoastlineQ.Bridge
#print axioms CoastlineQ.Bridge.produce
#print axioms CoastlineQ.Bridge.crossing
#print axioms CoastlineQ.Bridge.closed_slices
#print axioms CoastlineQ.Bridge.contradiction
