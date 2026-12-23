import TwoShores
import BarrierConclusion

/-! Even when every single input is promised to have both types of
addresses, determining the common first bit of the isolated addresses
is equivalent to P = NP. The orientation of the geometric flip itself
is known throughout. No decision of whether a hole exists is needed. -/
namespace BarrierRoundTrip.Shores
open Complexity
open Stars (W live vertex isolated edge)
open scoped Classical
noncomputable section

def hole (y a : W) := vertex y a ∧ ¬live y a
def zero (y : W) := List.replicate (pairSnd y).length false
def domain (y : W) := region y ∧ 2 ≤ (pairSnd y).length ∧
  ∀ a b, hole y a → hole y b → side a = side b

def Direction := ∃ d : W → Prop, FPPred d ∧
  ∀ y, domain y → ∀ a, hole y a → (d y ↔ side a = true)

def ZeroWitness := ∃ g ∈ FP, ∀ y, domain y → live y (zero y) → edge y (zero y) (g y)

def Pick := ∃ f ∈ FP, ∀ y, domain y → hole y (f y)

theorem width {x y : W} (h : Instance x y) : (pairSnd y).length = span x := by
  have e := (h.2.1 _).mpr (show (repeated x false).length = span x from List.length_replicate)
  exact (Stars.address_length e).trans List.length_replicate

theorem admissible {x y : W} (h : Instance x y) : domain y := by
  refine ⟨both h,by rw [width h,span];omega,fun a b ha hb => ?_⟩
  exact Bool.eq_iff_iff.mpr ((bit h ha.1 ha.2).trans (bit h hb.1 hb.2).symm)

theorem zero_vertex {x y : W} (h : Instance x y) : vertex y (zero y) :=
  (h.2.1 _).mpr (List.length_replicate.trans (width h))

theorem zero_live {x y : W} (h : Instance x y) : live y (zero y) ↔ x ∈ SAT3 := by
  rw [h.2.2 _ (zero_vertex h),sideCheck]
  have first : side (zero y) = false := by
    rw [zero,width h]
    exact repeated_side x false
  rw [first]
  rfl

theorem same_input :
    ∃ g ∈ FP, ∀ x, let y := g x
      domain y ∧ (live y (zero y) ↔ x ∈ SAT3) ∧
      (∀ a, hole y a → (side a = true ↔ x ∈ SAT3)) ∧
      (∀ a, hole y a → (side a = true ↔ live y (zero y))) ∧
      (Static.value (Static.base y) (zero y) = 1 ↔ x ∉ SAT3) ∧
      (∀ a, hole y a → Static.value (Static.base y) a = 1) := by
  obtain ⟨g,fp,all⟩ := build
  refine ⟨g,fp,fun x => ?_⟩
  have h := all x
  have read := zero_live h
  exact ⟨admissible h,read,fun a v => bit h v.1 v.2,fun a v =>
    (bit h v.1 v.2).trans read.symm,
    ((h.1 _ (zero_vertex h)).2.2.2).trans (not_congr read),
    fun a v => ((h.1 _ v.1).2.2.2).mpr v.2⟩

theorem direction_iff : Direction ↔ P = NP := by
  constructor
  · rintro ⟨d,fp,dec⟩
    obtain ⟨g,hg,ok⟩ := build
    apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    apply (fp.comp hg).of_iff
    intro x
    have h := ok x
    have promise := admissible h
    obtain ⟨a,v,no⟩ := promise.1.2.1
    exact (dec _ promise a ⟨v,no⟩).trans (bit h v no)
  · intro eq
    obtain ⟨f,fp,sol⟩ := Stars.find_of_eq eq
    refine ⟨fun y => side (f y) = true,side_fp fp,fun y h a v => ?_⟩
    dsimp only
    rw [h.2.2 (f y) a (sol y h.1.2.1) v]

theorem pick_iff : Pick ↔ P = NP := by
  constructor
  · rintro ⟨f,fp,ok⟩
    apply direction_iff.mp
    refine ⟨fun y => side (f y) = true,side_fp fp,fun y h a v => ?_⟩
    dsimp only
    rw [h.2.2 (f y) a (ok y h) v]
  · intro eq
    obtain ⟨f,fp,ok⟩ := Stars.find_of_eq eq
    exact ⟨f,fp,fun y h => ok y h.1.2.1⟩

theorem zero_fp : zero ∈ FP := (UnaryFn.length pairSnd_mem_FP).replicate_mem_FP false

theorem zero_iff : ZeroWitness ↔ P = NP := by
  constructor
  · rintro ⟨f,fp,sol⟩
    obtain ⟨g,hg,ok⟩ := build
    have a := mem_FP_comp hg zero_fp
    have test := (Stars.vertex_fp hg a).and (Stars.extension_fp hg a (mem_FP_comp hg fp))
    apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    apply test.of_iff
    intro x
    exact ⟨fun hit => (zero_live (ok x)).mp ⟨_,hit⟩,fun sat =>
      sol _ (admissible (ok x)) ((zero_live (ok x)).mpr sat)⟩
  · intro eq
    let V : Language := {t | edge (pairFst t) (zero (pairFst t)) (pairSnd t)}
    have a := mem_FP_comp pairFst_mem_FP zero_fp
    have p : V ∈ P := FPPred.mem_P ((Stars.vertex_fp pairFst_mem_FP a).and
      (Stars.extension_fp pairFst_mem_FP a pairSnd_mem_FP))
    obtain ⟨f,fp,good⟩ := ReturnSearch.selector eq (Polynomial.X+1) p
    refine ⟨f,fp,fun y _ h => ?_⟩
    obtain ⟨w,win⟩ := h
    have le : w.length ≤ (pairFst y).length+1 := SAT.ThreeSAT.witness_length_le _ _ win.2.1
    have yes : y ∈ polyExistsLang (Polynomial.X+1) V :=
      ⟨w,by rw [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X]
            exact le.trans (Nat.succ_le_succ (pairFst_length_le y)),
        by simpa only [V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using win⟩
    have r : pair y (f y) ∈ V := (good y yes).2
    simpa only [V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using r

theorem split :
    (Direction ↔ Pick) ∧ (Pick ↔ ZeroWitness) ∧ (ZeroWitness ↔ Static.RoundTrip) :=
  ⟨direction_iff.trans pick_iff.symm,pick_iff.trans zero_iff.symm,
    zero_iff.trans Static.roundtrip_iff.symm⟩

end
end BarrierRoundTrip.Shores
#print axioms BarrierRoundTrip.Shores.same_input
#print axioms BarrierRoundTrip.Shores.direction_iff
#print axioms BarrierRoundTrip.Shores.pick_iff
#print axioms BarrierRoundTrip.Shores.zero_iff
#print axioms BarrierRoundTrip.Shores.split
