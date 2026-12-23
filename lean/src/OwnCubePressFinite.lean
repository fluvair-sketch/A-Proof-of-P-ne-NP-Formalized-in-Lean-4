import OwnCubePressTarget

/-! On every fixed page the budgeted codes eventually have no
mixed signatures at all, even against sources outside that page.
The level may grow with the page. No generic SAT algorithm is
used to establish the finite bound. -/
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
open PNP.TriangleSimulation (signature signature_refines)
open PNPBlueprint.FixedAlternation.NativeSafety (nativeStepWordEq_FP)

theorem short_words (n : ℕ) : ∃ S : Finset Bits, ∀ x : Bits, x.length≤n → x∈S := by
  choose U h using FinalWeave.Cube.pool
  refine ⟨(Finset.range (n+1)).biUnion U,fun x lo => ?_⟩
  exact Finset.mem_biUnion.mpr ⟨x.length,Finset.mem_range.mpr (by omega),(h x.length x).mpr rfl⟩

def request (z : Bits) := pair (send z) [false,true]

theorem test_word (z : Bits) :
    ∃ N, ∀ k≥N, ∀ y, view k z=view k y → send z=send y := by
  have pred : FPPred (fun a => a=request z) :=
    nativeStepWordEq_FP id_mem_FP (constFn_mem_FP _)
  obtain ⟨N,test⟩ := PNP.ClockBridge.captured_of_mem_P_of_sweep
    PNP.ClockBridge.markedSweep pred.mem_P
  refine ⟨N,fun k ge y same => ?_⟩
  have first := (test.mono ge).constant_on_types (u:=request z) (v:=request y) same
  have e : request y=request z := (decide_eq_decide.mp first).mp rfl
  simpa [request] using congrArg pairFst e.symm

theorem single (z : Bits) : ∃ N, ∀ k≥N, ¬mixed k z := by
  obtain ⟨N,limit⟩ := test_word z
  refine ⟨N,fun k high => ?_⟩
  rintro ⟨⟨x,xy,on⟩,⟨y,yy,off⟩⟩
  have same : send x=send y := (limit k high x xy.symm).symm.trans (limit k high y yy.symm)
  have eq : Live (send x) [false,true] := (truth x _ _).mpr ⟨rfl,.inr on⟩
  rw [same,truth] at eq
  exact off (eq.2.resolve_left (by decide))

theorem one_page (R : Bits → Bits) (p : Bits) :
    ∃ N, ∀ k≥N, ∀ c : Bits, c.length≤p.length^3 → ¬mixed k (R (pair p c)) := by
  obtain ⟨S,contains⟩ := short_words (p.length^3)
  choose level ok using fun c => single (R (pair p c))
  refine ⟨S.sup level,fun k high c fee => ok c k ?_⟩
  exact (Finset.le_sup (f:=level) (contains c fee)).trans high

variable {j pad a b : ℕ} {M : TM j} {ρ : Polynomial ℕ} {R : Bits → Bits}

theorem lower_collision (le : a≤b) (hit : Collision M pad ρ R b) :
    Collision M pad ρ R a := by
  obtain ⟨φ,ψ,l,r,sz,fit,yes,no,good,eq⟩ := hit
  obtain ⟨g,relation⟩ := signature_refines le
  refine ⟨φ,ψ,l,r,sz,fit,yes,no,good,?_⟩
  unfold view at eq
  have smaller := congrArg g eq
  rw [relation,relation] at smaller
  exact smaller

theorem stops (M : TM j) (pad : ℕ) (ρ : Polynomial ℕ) (R : Bits → Bits) :
    ∃ k, ¬Collision M pad ρ R k := by
  obtain ⟨N,all⟩ := one_page R (Shore.page M pad)
  refine ⟨N,?_⟩
  rintro ⟨φ,ψ,_,_,_,_,_,_,⟨_,_,fee,_,_,_,yes,no⟩,eq⟩
  exact all N le_rfl _ fee.2.1 ⟨⟨_,rfl,yes⟩,⟨_,eq.symm,no⟩⟩

def cutoff (M : TM j) (pad : ℕ) (ρ : Polynomial ℕ) (R : Bits → Bits) :=
  Nat.find (stops M pad ρ R)

theorem threshold :
    Collision M pad ρ R a ↔ a<cutoff M pad ρ R := by
  constructor
  · intro hit
    by_contra! high
    exact Nat.find_spec (stops M pad ρ R) (lower_collision high hit)
  intro below
  exact Classical.byContradiction fun no =>
    (Nat.not_le_of_gt below) (Nat.find_min' (stops M pad ρ R) no)

end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.single
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.one_page
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.threshold
