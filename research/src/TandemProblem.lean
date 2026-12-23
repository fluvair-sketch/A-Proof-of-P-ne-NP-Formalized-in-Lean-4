import TandemBoards
import BlendStrategy

/-! The original short-price read-order experiment now starts
from a single complete visible middle board. Both expanded SAT
instances are positive on the hard family. The join alone asks
whether one ticket works for both expansions. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {u v : TotalAssignment} {s : Values}

def query (z : Bits) := Blend.setAt (emit true z) (emit false z) true true
def bad (z : Bits) := ¬Blend.safe (emit true z) (emit false z) true true
def find (R : Bits → Bits) := ∀ z, bad z → pair (query z) (R z)∉body

theorem start_fp : middle∈FP :=
  mem_FP_of_eq Overall.fixed_fp (fun x => (Overall.hit x).symm)
theorem query_fp : query∈FP := Blend.regular (fast true) (fast false) _ _
theorem overlap (z : Bits) : bad z ↔ Overall.clean z ∧ test z :=
  (Blend.coincidence (typed z true) (typed z false)).trans (intersection z)

theorem source (x : Bits) : bad (middle x) ↔ x∈SAT.language :=
  (Blend.coincidence (typed (middle x) true) (typed (middle x) false)).trans (hard x)

def language : Language := {z | bad z}
theorem lower : SAT.language ≤ₚ language :=
  ⟨_,start_fp,fun x => (source x).symm⟩

theorem admits (h : bad z) :
    let X := emit true z
    let Y := emit false z
    let n := Blend.scale X Y
    let C := Blend.showBits X Y
    X∈ThreeSAT.language ∧ Y∈ThreeSAT.language ∧ Pick.page n∈Shore.Q ∧
    Blend.safe X Y true false ∧ Blend.safe X Y false true ∧ Blend.safe X Y false false ∧
    (C true false).length=(C true true).length ∧
    (C false true).length=(C true true).length ∧ (C true true).length≤(Pick.page n).length^3 ∧
    ∃ t, ∃ f : Bool → Bits, Function.Injective f ∧ ∀ b, Blend.echo n t b (f b) ∧
      rawTest (Pick.page n) (C true true) (f b)≠[true] :=
  ⟨(solved _ _).mpr ((overlap z).mp h).1,(solved _ _).mpr ((overlap z).mp h).1,
    Blend.charge_split _ _ h⟩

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
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (lower.mem_P (u.mem_P (P_compl d.cheap)))
  intro eq
  obtain ⟨R,r,h⟩ := Pick.only_series.mpr eq
  refine ⟨_,mem_FP_comp query_fp r,fun z v => ?_⟩
  let x := emit true z
  let y := emit false z
  exact (h (Blend.scale x y) (Blend.showBits x y true true)
    ((Blend.printed x y).2.1 true true).2.1 v).2

theorem complete_language : NPComplete language := by
  have u : language ≤ₚ CNFSAT.language := by
    refine ⟨_,Cobham.appendFn_mem_FP (fast true) (fast false),fun z => ?_⟩
    have h := intersection z
    rw [language,Set.mem_ofPred_eq,overlap]
    change _ ↔ (board z true).encode++(board z false).encode∈CNFSAT.language
    rw [←CNF.encode_append,CNFSAT.encode_mem_language_iff,h]
  exact NPComplete.of_mem_of_reduction SAT.NPHard_language
    (u.mem_NP SAT.language_mem_NP) lower

end
end KnotRoundTrip.Next.Shore.Tandem
