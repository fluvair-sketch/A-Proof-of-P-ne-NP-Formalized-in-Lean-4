import FWStopPair

/-! Keep even a final prefix-preserving OR merge and its two different
    mixed KEEP failures. Track the camera time separately from the
    failed trial name. The source test only asks for existence. -/
namespace FinalWeave.MergeBills
open Complexity Complexity.CircuitCode KnotRoundTrip.Next Coast.Native
open CoastlineQ CoastlineQ.Own Quant CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Record Process)
open Feedback.Native (agrees demand)
open PNP.Weaving (Supply)
open PNP.Replay (Slot Run)
open PNP.ArithmeticTransfer (Joint)
open Pairs (Input)
open Mask (pin label)
open Paid (signal)
open scoped Classical
noncomputable section
variable {u n j l d : ℕ} {m : Cube.Machines} {q : Process m} {A : TM j}
    {B : Port.Board (3*u)} {p z x y : Bits} {F H R : Bits → Bits}
    {T : Finset Bits} {C D G : RawCircuit}

/-- At the earlier physical release the first side loses the other
    cut. At half release the second side loses the first cut. -/
theorem lost (s : Supply) (a b : Run (3*u)) (S U : Finset (Slot (3*u)))
    (i j k : Slot (3*u)) (si : i∈S) (sj : j∉S) (sk : k∉S)
    (ui : i∈U) (uj : j∈U) (uk : k∉U) :
    let X := Allocate.allocate s a Sᶜ
    let Y := Allocate.allocate s b Uᶜ
    ¬StopCross.both X.toBook U ∧ ¬StopCross.both Y.toBook S := by
  intro X Y
  have diff (V : Finset (Slot (3*u))) (c e : Slot (3*u)) (hit : c∈V) (miss : e∉V) :
      StopParity.part V (pin c+pin e) ≠ StopParity.part V (pin c+pin c) := by
    rw [StopParity.cmp,StopParity.cmp]
    simp [SquareMask.bit_eq,Mask.bit,hit,miss]
  have zero (c : Slot (3*u)) : pin c+pin c=0 := by
    funext i
    exact (by decide : ∀ x : Mask.F, x+x=0) (pin c i)
  have left := Allocate.invisible s a Sᶜ (pin j+pin k) (by
    intro x out
    have ne1 : x≠j := fun eq => out (eq.symm ▸ Finset.mem_compl.mpr sj)
    have ne2 : x≠k := fun eq => out (eq.symm ▸ Finset.mem_compl.mpr sk)
    simp [pin,ne1,ne2])
  have right : signal Y.toBook.second (pin i+pin j)=0 :=
    Allocate.invisible s b U (pin i+pin j) (by
      intro x out
      have ne1 : x≠i := fun eq => out (eq.symm ▸ ui)
      have ne2 : x≠j := fun eq => out (eq.symm ▸ uj)
      simp [pin,ne1,ne2])
  constructor
  · intro read
    apply diff U j k uj uk
    exact read.1 _ _ (StopParity.pair_even ..) (StopParity.pair_even ..)
      (by rw [zero,map_zero];exact left)
  intro read
  apply diff S i j si sj
  exact read.2 _ _ (StopParity.pair_even ..) (StopParity.pair_even ..)
    (by rw [zero,map_zero];exact right)

def separate (s : Supply) (r : Record q A l B) (P : Pairs p n)
    (f : Slot (3*u) → Input n) (z : Bits) :=
  let S := Press.opened r (r.clock r.last+1)
  ∃ t, let U := Press.opened r t
    S={r.last} ∧ S ⊂ U ∧ U.card=2^(3*u)/2 ∧
    ∃ X Y : Joint s u,
      X.run=Press.replay s P z f S false ∧ Y.run=Press.replay s P z f U false ∧
      X.run≠Y.run ∧ StopCross.meets X S ∧ StopCross.meets Y U ∧
      ¬StopCross.both X.toBook U ∧ ¬StopCross.both Y.toBook S

theorem post (s : Supply) (r : Record q A l B) (P : Pairs p n)
    (f : Slot (3*u) → Input n) (pos : 0<u) (inj : Function.Injective f)
    (sat : z∈SAT.language) : separate s r P f z := by
  let S := Press.opened r (r.clock r.last+1)
  obtain ⟨t,single,sub,half,_,_⟩ := StopJoint.first_and_half r pos
    (StopJoint.every_time s r pos P f inj sat)
  let U := Press.opened r t
  change S={r.last} at single
  change S ⊂ U at sub
  let play := fun V => Press.replay s P z f V false
  have read (V) : (play V).Zhat-(play V).F=Press.mask V :=
    (Press.run_total s P z f V false).trans (Press.observed s P z f V false inj sat)
  have top : U.card < Fintype.card (Slot (3*u)) := by
    rw [Fintype.card_fin]
    have nz := Nat.two_pow_pos (3*u)
    change U.card=2^(3*u)/2 at half
    omega
  have outside : ∃ k, k∉U := by
    by_contra! all
    rw [Finset.eq_univ_of_forall all,Finset.card_univ] at top
    exact (lt_irrefl _) top
  obtain ⟨k,off⟩ := outside
  obtain ⟨j,inside,away⟩ := Finset.exists_of_ssubset sub
  have base : r.last∈S := single.symm ▸ Finset.mem_singleton_self _
  have ne : play S ≠ play U := by
    intro eq
    have same := read S
    rw [eq,read] at same
    have cell := congrArg (fun Z : PNP.Replay.Square (3*u) => Z j k) same
    have diff : j≠k := fun h => off (h ▸ inside)
    change j∈U at inside
    change j∉S at away
    simp [Press.mask,diff,inside,away] at cell
  exact ⟨t,single,sub,half,Allocate.allocate s (play S) Sᶜ,Allocate.allocate s (play U) Uᶜ,
    rfl,rfl,ne,StopCross.one_cut s _ pos _,StopCross.one_cut s _ pos _,
    lost s _ _ S U r.last j k base away (fun m => off (sub.1 m)) (sub.1 base) inside off⟩

/-- This is conditional on the actual OR and prefix premises. It does
    not assume a universal solution, nor manufacture an OR witness. -/
theorem terminal (s : Supply) (r : Record q A l B) (pos : 0<u)
    (P : Pairs (Shore.page A l) n) (f : Slot (3*u) → Input n)
    (source : Press.SourceTest R) (inj : Function.Injective f)
    (a : Trail.Final F H (Shore.page A l) (d+1) T)
    (free : Trail.failure F H (Shore.page A l) d ∉ Cube.forcedSet (Shore.page A l))
    (one : Cube.Fault (Shore.page A l) C.encode x)
    (other : Cube.Fault (Shore.page A l) D.encode y)
    (read : ∀ w : Bits, w.length=width (Select.packet A l).w →
      Binary.observe G w=(Binary.observe C w || Binary.observe D w))
    (keep : agrees (Shore.page A l) G.encode (Trail.log F H (Shore.page A l) d).tests) :
    let page := Shore.page A l
    let last := Trail.failure F H page d
    let pack := Select.packet A l
    let image := fun c => R (Complexity.pair page c)
    (last∈T ∧ Borrow.mixed pack C D last ∧
      ∃ v, v∉T ∧ v≠last ∧ v.length=Shore.width page ∧ Borrow.mixed pack C D v) ∧
    separate s r P f (image G.encode) ∧
    ∀ S dir, Press.replay s P (image G.encode) f S dir =
      Press.replay s P (image C.encode) f S dir ∧
      Press.replay s P (image G.encode) f S dir =
      Press.replay s P (image D.encode) f S dir := by
  have valid : Shore.page A l∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own A l
  have yes := RefundTag.positive a source valid keep.1
  have c := RefundTag.positive a source valid one.1
  have d' := RefundTag.positive a source valid other.1
  exact ⟨LastStep.last_two_mixed a free one other read keep,post s r P f pos inj yes,
    fun S dir => ⟨LastStep.same_run s P f inj yes c S dir dir,
      LastStep.same_run s P f inj yes d' S dir dir⟩⟩

end
end FinalWeave.MergeBills
#print axioms FinalWeave.MergeBills.lost
#print axioms FinalWeave.MergeBills.post
#print axioms FinalWeave.MergeBills.terminal
