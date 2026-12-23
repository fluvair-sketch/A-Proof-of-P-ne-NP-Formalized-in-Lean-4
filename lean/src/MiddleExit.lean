import MiddleK15
import MiddleLoss

/-! Joint entry. Original task and P board include the requested
compatibility convention. The right arm receives only the P board.
A local positive answer and a failed joint lift can coexist. -/
namespace Elevator.Middle
open Complexity Complexity.SAT BarrierRoundTrip
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

theorem extra_iff {m : State} {l : W} (p : acceptsLeft m l) :
    (∃ a∈opened m, a∉compatible m l) ↔ m=both := by
  constructor
  · rintro ⟨a,h,e⟩
    have hit := (Finset.mem_filter.mp h).2
    rw [align p] at e
    have same : a=lost (phase l) := by
      by_contra ne
      exact e (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
    obtain ⟨b,q,ne⟩ := hit
    have diff : phase l≠b := fun eq => ne (same.trans (congrArg lost eq))
    have both_on : ∀ s : State, ∀ x y : Bool,
        allow s x=true → allow s y=true → x≠y → s=both := by decide
    exact both_on m _ _ (lread p) q diff
  · rintro rfl
    exact ⟨lost (phase l),Finset.mem_filter.mpr ⟨Finset.mem_univ _,free _⟩,by
      rw [align p];exact Finset.notMem_erase _ _⟩

theorem k15_right :
    ∃ G, Reverse.Compiler G ∧ (∀ a : Slot, rebuild G a∈FP) ∧
      ∀ l : W, acceptsLeft both l → ∀ i : Corner,
        (Reverse.current G (seed both) i=(fun _ _ => false)) ∧
        signal G both l i=TwistSeal.charge ∧
        (∃ v, Reverse.useSecond (fresh G both (lost (phase l))) i v) ∧
        (right both (lost (phase l))).encode∈ThreeSAT.language ∧
        (∀ r, acceptsRight both (lost (phase l)) r → ¬∃ x, matchPlate l r x) ∧
        (∀ n v r, PlainSeal.closed n v → Return.cleanToMiddle (signal G both l i) n v r →
          ∃ j : ℤ, 0<j ∧ j≤n ∧ ∃ s, Return.defect (signal G both l i) v r j s) := by
  obtain ⟨G,g⟩ := Reverse.build
  refine ⟨G,g,rebuild_fp g,fun l p i => ?_⟩
  obtain ⟨u,w⟩ := charges g p i
  obtain ⟨a,b,c,_⟩ := genuine g p i
  exact ⟨u,w,a,b,c,fun _ _ _ closed clean => (second_only g p i _ _ _ closed clean).2⟩

theorem verdict (m : State) (l r : W) :
    let localBoard := question m false l r
    let sharedBoard := question m true l r
    ((rightBoard localBoard∈ThreeSAT.language ∧ rightBoard sharedBoard∉ThreeSAT.language) ↔
        m=both ∧ mentioned l r (false,false) ∧ mentioned l r (true,true)) ∧
    (∀ z, z∈source ↔ rightBoard (compress z)∈ThreeSAT.language) := by
  intro localBoard sharedBoard
  refine ⟨?_,end_to_end⟩
  unfold localBoard sharedBoard rightBoard
  rw [answer,answer,obstruction]

/-- Polynomial computation on a late, deterministic expansion can
be run from the middle. The hypothesis is used only for the NP test.
There is no original-board argument on either side of the conclusion. -/
theorem anticipates (eq : P=NP) {g : W → W} (fp : g∈FP) {A : Language} (a : A∈NP) :
    {m : W | g m∈A}∈P := by
  have p : A∈P := eq.symm ▸ a
  have e : FPPred (fun z => z∈A) := exists_decisionFn_of_mem_P p
  exact FPPred.mem_P (e.comp fp)

end
end Elevator.Middle
#print axioms Elevator.Middle.extra_iff
#print axioms Elevator.Middle.k15_right
#print axioms Elevator.Middle.verdict
#print axioms Elevator.Middle.anticipates
