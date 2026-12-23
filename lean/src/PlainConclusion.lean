import PlainCap
import PlainControl

/-! Ordinary single-circuit conclusion. The gate that accepts a negative
is read from the very same packet that was returned. The cut is fixed
at construction time. No second-sheet or register construction is used. -/
namespace BarrierRoundTrip.Plain
open Complexity
open Stars (W vertex live)
open Weave.OddCube (Corner)
open Thread (Built Strong Public)
open scoped Classical
noncomputable section

def declines (g f : W → W) (x a : W) := !Cut.tag (f (pair (g x) a))

theorem reads {g f : W → W} (fg : g ∈ FP) (ff : f ∈ FP) : Public (declines g f) := by
  have packed := mem_FP_pair (mem_FP_comp pairFst_mem_FP fg) pairSnd_mem_FP
  apply (Cut.tag_public.comp (mem_FP_comp packed ff)).not.of_iff
  intro z
  simp [Function.comp_apply,declines]

def Ordinary (g : W → W) :=
  ∃ f ∈ FP, down f ∈ FP ∧ back ∈ FP ∧ Public (declines g f) ∧
    ∀ x, works x (g x) (declines g f x) ∧
      ∀ a, vertex (g x) a →
        let w := f (pair (g x) a)
        answer (g x) a w ∧
        back (down f (pair (g x) a)) = pair (g x) a ∧
        ((∀ i, routed (g x) a i i w) ↔ live (g x) a) ∧
        (declines g f x a=true ↔ Static.value (Static.base (g x)) a=1)

theorem powered {g : W → W} (fg : g ∈ FP) (ok : ∀ x, Built x (g x))
    (program : Honest g) : Ordinary g := by
  obtain ⟨f,ff,all⟩ := program
  have exactAt (x a : W) (v : vertex (g x) a) : declines g f x a=true ↔ ¬live (g x) a := by
    rw [declines,← (once (all _ _ v).1).2.2]
    cases Cut.tag (f (pair (g x) a)) <;> decide
  refine ⟨f,ff,down_fp ff,back_fp,reads fg ff,fun x => ⟨?_,?_⟩⟩
  · apply (works_iff (ok x) _).mpr
    intro a q
    have v := ((ok x).2.1 _).mpr (Thread.allowed.mp q)
    apply Bool.eq_iff_iff.mpr
    rw [exactAt x a v,Thread.marked,decide_eq_true_iff,Shores.hole,and_iff_right v]
  · intro a v
    obtain ⟨h,same⟩ := all x a v
    refine ⟨h,same,?_,(exactAt _ _ v).trans (((ok x).1 _ v).2.2.2).symm⟩
    constructor
    · intro allR
      exact ⟨_,((literal (ok x).1 _ _ _ _).mp (allR Weave.OddCube.origin)).2⟩
    · exact fun liveAt i => (literal (ok x).1 _ i i _).mpr ⟨rfl,(once h).2.1.mpr liveAt⟩

theorem ordinary_iff {g : W → W} (fg : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    Ordinary g ↔ P = NP := by
  constructor
  · rintro ⟨f,ff,_,_,_,all⟩
    exact (honest_iff fg ok).mp ⟨f,ff,fun x a v =>
      ⟨((all x).2 a v).1,((all x).2 a v).2.1⟩⟩
  · exact fun eq => powered fg ok ((honest_iff fg ok).mpr eq)

/-- A stronger requirement allowing no negative exit, even on a
single input, for any corner and radius. -/
def RawClosure (g : W → W) := ∃ x i n v r,
  conservative x (g x) i n v r ∧ PlainSeal.closed n v

theorem forbidden {g : W → W} (ok : ∀ x, Built x (g x)) : ¬RawClosure g := by
  rintro ⟨x,i,n,v,r,pass,close⟩
  exact no_closed_flow (ok x) i n ⟨v,r,pass,close⟩

/-- Deducing raw conservative closure from correct ordinary returns
would finish separation. Neither is an axiom of the other. -/
theorem exit {g : W → W} (fg : g ∈ FP) (ok : ∀ x, Built x (g x)) (U : BooleanOracle) :
    (¬RawClosure g) ∧
    ((Ordinary g → RawClosure g) ↔ P ≠ NP) ∧
    ((Ordinary g → ThreeBarriers.OracleExport U) ↔ P ≠ NP) ∧
    (Static.RoundTrip ↔ Ordinary g) := by
  rw [ordinary_iff fg ok]
  exact ⟨forbidden ok,⟨fun step eq => forbidden ok (step eq),fun ne eq => (ne eq).elim⟩,
    ThreeBarriers.proposed_exit U,Static.roundtrip_iff⟩

/-- All assertions use one fixed explicit generator and ordinary
machine classes. "For each x" and "there is one rule for all x" are
kept apart. Only equivalences to the open separation are concluded. -/
theorem result :
    ∃ g ∈ FP, (∀ x, Strong x (g x)) ∧
      (∀ x, (∃! a, spare (g x) a) ∧ (∑ a ∈ Thread.ports x, weight (g x) a)=1 ∧
        (∀ i, input x (g x) i = TwistSeal.charge) ∧
        ∃ d, Public d ∧ works x (g x) (d x)) ∧
      ¬RawClosure g ∧ (Ordinary g ↔ P = NP) ∧ (Uniform g ↔ P = NP) ∧
      ((∀ d, Public d → (∀ x, sound x (g x) (d x)) →
        ∃ x, 3 ≤ price x (g x) (d x)) ↔ P ≠ NP) ∧
      ((∀ k, Trace.blocked g Trace.frame k 1) ↔ P ≠ NP) ∧
      ((∀ k n, Trace.blocked g Trace.frame k n) ↔ P ≠ NP) := by
  obtain ⟨g,fp,good⟩ := Thread.program
  have ok (x) := (good x).1
  exact ⟨g,fp,good,fun x => ⟨exactly_one (ok x),unit (ok x),computed (ok x),per_input (ok x)⟩,
    forbidden ok,ordinary_iff fp ok,uniform_iff fp ok,separate fp ok,
    (Trace.equal_width fp ok).2,(Trace.equal_width fp ok).1⟩

end
end BarrierRoundTrip.Plain
#print axioms BarrierRoundTrip.Plain.powered
#print axioms BarrierRoundTrip.Plain.ordinary_iff
#print axioms BarrierRoundTrip.Plain.forbidden
#print axioms BarrierRoundTrip.Plain.exit
#print axioms BarrierRoundTrip.Plain.result
