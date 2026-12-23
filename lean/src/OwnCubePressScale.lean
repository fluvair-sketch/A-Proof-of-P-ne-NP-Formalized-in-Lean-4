import OwnCubePressFinite

/-! Every sufficiently long active page already has the collision
at level one. That level has only singleton-state probes and cannot
even protect the second batch. For the original problem one needs
unbounded cutoffs. A fixed negative control source suffices for
this equivalence; it is not a correct decider. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Shared
open PNP.TriangleSimulation (signature inventory mem_inventory)
open Saturation hiding W
open _root_.Weave.Anchored (Rows Accepts)
open PNP.Transfer (Reader)
variable {j pad : ℕ} {M : TM j} {ρ : Polynomial ℕ} {R : Bits → Bits}
    {u : Rows}

theorem first_level (x y : Bits) : signature 1 x=signature 1 y := by
  change (inventory 1).map (fun c => c.answer x)=(inventory 1).map (fun c => c.answer y)
  apply List.map_congr_left
  rintro ⟨d,m,t⟩ mem
  obtain ⟨_,lo,hi⟩ := mem_inventory.mp mem
  change 0<m at lo
  change m≤1 at hi
  obtain rfl : m=1 := by omega
  exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) (_ : Fin 1))

theorem start (test : Second R) (contract : Drop.Contract ρ)
    (alive : M.qstart≠M.qhalt) (big : 131072≤(Shore.page M pad).length) :
    1<cutoff M pad ρ R := by
  refine threshold.mp ⟨probe true,probe false,(probe_law true).1,(probe_law false).1,
    (probe_law false).2.2.1.symm,(probe_law true).2.2.2.trans big,
    (probe_law true).2.1.mpr rfl,mt (probe_law false).2.1.mp Bool.false_ne_true,
    two_on test contract alive big,?_⟩
  exact first_level _ _

theorem too_early (L : Layout) (legal : Accepts u) {r : Reader} (small : r.level≤1)
    (z : Bits) (neg : z∉SAT.language) : ¬side L u r true := by
  intro side
  obtain ⟨yes,no⟩ := (negative L legal).mp side z
  have miss := Bool.eq_false_iff.mpr (mt yes neg)
  have hit := no miss
  obtain ⟨f,eq⟩ := PNP.TriangleSimulation.signature_refines small
  have same := congrArg f (first_level (pair (send z) [false,true]) (pair (send z) [false,false]))
  rw [eq,eq] at same
  exact Bool.false_ne_true (miss.symm.trans ((congrArg r.decode same).trans hit))

theorem bounded (collapse : Complexity.P=Complexity.NP) :
    ∃ N, ∀ (j : ℕ) (M : TM j) pad ρ R, cutoff M pad ρ R≤N := by
  obtain ⟨s⟩ := PNP.ArithmeticTransfer.supply_of_collapse collapse
  obtain ⟨L⟩ := available
  refine ⟨s.reader.level,fun j M pad ρ R => ?_⟩
  by_contra! high
  obtain ⟨_,_,_,hit,_⟩ := press_both L s.legal _ (threshold.mpr high)
  have law (mode) : side L s.middle s.reader mode :=
    fun _ live => s.hit _ live
  obtain ⟨on,off⟩ := hit _ _ le_rfl le_rfl (law false) (law true)
  exact Bool.false_ne_true (off.symm.trans on)

theorem unbounded (fp : R∈FP) (test : Second R) (contract : Drop.Contract ρ)
    (alive : M.qstart≠M.qhalt) :
    PNP.ArithmeticTransfer.SourceTransfer ↔ ∀ H k, ∃ pad≥H, k<cutoff M pad ρ R := by
  rw [Positive.Lap.r1_strength]
  constructor
  · intro sep H k
    obtain ⟨pad,high,same⟩ := embed sep fp test contract alive H k
    exact ⟨pad,high,threshold.mp same⟩
  intro every collapse
  obtain ⟨N,low⟩ := bounded collapse
  obtain ⟨pad,_,hit⟩ := every 0 N
  exact (low _ M pad ρ R).not_gt hit

local notation "controlTM" => Feedback.Native.Example.source

theorem fixed_negative (fp : R∈FP) (test : Second R) (contract : Drop.Contract ρ) :
    PNP.ArithmeticTransfer.SourceTransfer ↔
      ∀ H k, ∃ pad≥H, ¬Shore.real controlTM pad ∧ Shore.page controlTM pad∉Shore.Q ∧
        k<cutoff controlTM pad ρ R := by
  have active : (controlTM).qstart≠(controlTM).qhalt := fun h => by contradiction
  rw [unbounded fp test contract active]
  obtain ⟨A,control⟩ := Feedback.Native.Example.arbitrary
  constructor
  · intro every H k
    obtain ⟨pad,high,bad⟩ := every (max A H) k
    obtain ⟨a,b,_⟩ := control pad (by omega)
    exact ⟨pad,by omega,b,a.2.1,bad⟩
  intro every H k
  obtain ⟨pad,l,_,_,bad⟩ := every H k
  exact ⟨pad,l,bad⟩
end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.start
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.too_early
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.bounded
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.unbounded
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.fixed_negative
