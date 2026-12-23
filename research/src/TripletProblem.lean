import TripletBoard
import TripletPrint
import TandemProblem

/-! Exactly the public-board experiment under the cubic cap.
Nothing here asserts a closed short guard on a negative self packet. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {s : Data} {u v : TotalAssignment}

def query (z : Bits) := Blend.setAt (emit true z) (emit false z) true true
def bad (z : Bits) := ¬Blend.safe (emit true z) (emit false z) true true
def find (R : Bits → Bits) := ∀ z, bad z → pair (query z) (R z)∉body

theorem query_fp : query∈FP := Blend.regular (fast true) (fast false) _ _
theorem overlap (z : Bits) : bad z ↔ Overall.clean z ∧ Tandem.test z :=
  (Blend.coincidence (typed z true) (typed z false)).trans (intersection z)

theorem problem (x : Bits) : bad (Tandem.middle x) ↔ x∈SAT.language :=
  (Blend.coincidence (typed (Tandem.middle x) true) (typed (Tandem.middle x) false)).trans (hard x)

def language : Language := {z | bad z}
theorem same : language=Tandem.language := by
  ext z
  exact (overlap z).trans (Tandem.overlap z).symm
theorem complete_language : NPComplete language := same.symm ▸ Tandem.complete_language

theorem selected {R : Bits → Bits} (q : find R) (z : Bits) :
    z∈language ↔ pair (query z) (R z)∉body := by
  obtain ⟨_,d⟩ := contract
  refine ⟨q z,fun t w => t ?_⟩
  let x := emit true z
  let y := emit false z
  exact Pick.missed d (Blend.scale x y) (Blend.showBits x y true true) w (R z)

theorem criterion : (∃ R∈FP, find R) ↔ Complexity.P=NP := by
  constructor
  · rintro ⟨R,p,q⟩
    obtain ⟨_,d⟩ := contract
    have u : language ≤ₚ bodyᶜ :=
      ⟨_,mem_FP_pair query_fp p,fun z => selected q z⟩
    exact complete_language.mem_P_iff_P_eq_NP.mp (u.mem_P (P_compl d.cheap))
  intro eq
  obtain ⟨R,r,h⟩ := Pick.only_series.mpr eq
  refine ⟨_,mem_FP_comp query_fp r,fun z v => ?_⟩
  let x := emit true z
  let y := emit false z
  exact (h (Blend.scale x y) (Blend.showBits x y true true)
    ((Blend.printed x y).2.1 true true).2.1 v).2

theorem condition (x : Bits) :
    let z := Tandem.middle x
    let X := emit true z
    let Y := emit false z
    let n := Blend.scale X Y
    let C := Blend.showBits X Y
    Elevator.Middle.asks z ∧ X∈ThreeSAT.language ∧ Y∈ThreeSAT.language ∧
    Overall.compress X=z ∧ Overall.compress Y=z ∧ X.length=Y.length ∧
    (∀ i j a b, Tandem.pairView (board z true) i j a b ↔ Tandem.pairView (board z false) i j a b) ∧
    Pick.page n∈Shore.Q ∧
    (∀ l h, Pick.fit n (C l h) ∧ (C l h).length=(C true true).length ∧
      ((l && h)=false → Blend.safe X Y l h)) ∧
    (¬Blend.safe X Y true true ↔ x∈SAT.language) := by
  let z := Tandem.middle x
  have p : Overall.clean z := (Overall.viable _).mpr (Overall.yes x)
  obtain ⟨q,k,_⟩ := Blend.printed (emit true z) (emit false z)
  exact ⟨(Overall.verdict _).mpr (Overall.yes x),(solutions _ _).mpr p,(solutions _ _).mpr p,
    returns _ _,returns _ _,balanced z,
    fun _ _ _ _ => (projection _ true _ _ _ _).trans (projection _ false _ _ _ _).symm,
    q,fun _ _ => (k _ _).2,problem _⟩

end
end KnotRoundTrip.Next.Shore.Triplet
