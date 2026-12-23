import BlendBoards

/-! One fixed pair of individually accepted short programs.
Their equal-cost join has a polynomial-time uniform failure-row
selector exactly under P=NP. This first version already holds for
two copies of a single input formula. -/
namespace KnotRoundTrip.Next.Shore.Blend
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant (Packet)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Pick (desc page arity)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF} {C : RawCircuit}
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open Pick (checkList clockBit reading satisfies bit stream)
variable {f g : ℕ → Pick.Block} {a d : BoolFormula} {l h : Bool}

def problem (x : Bits) := setAt x x true true
def handles (R : Bits → Bits) :=
  ∀ x, ¬safe x x true true → pair (problem x) (R (problem x))∉body

theorem equivalence (x : Bits) :
    let y := ThreeSAT.reduction x
    x∈SAT.language ↔ ¬safe y y true true := by
  obtain ⟨φ,e,k⟩ := BarrierRoundTrip.Lift.canonical x
  dsimp only
  rw [ThreeSAT.mem_language_iff_reduction_mem,e,ThreeSAT.encode_mem_language_iff,coincidence k k]
  have f : (φ++φ).Satisfiable ↔ φ.Satisfiable := by
    simp only [CNF.Satisfiable,CNF.eval_append,Bool.and_self]
  exact (and_iff_right k).trans f.symm

def gap : Language := {x | ¬safe x x true true}
theorem reduceSAT : SAT.language ≤ₚ gap := by
  exact ⟨_,ThreeSAT.reduction_mem_FP,fun x => equivalence x⟩

theorem on_failure {R : Bits → Bits} (q : handles R) (x : Bits) :
    x∈gap ↔ pair (problem x) (R (problem x))∉body := by
  obtain ⟨_,d⟩ := contract
  refine ⟨q x,fun t w => t ?_⟩
  exact Pick.missed d (scale x x) (showBits x x true true) w (R (problem x))

theorem strategies : (∃ R∈FP, handles R) ↔ Complexity.P=NP := by
  constructor
  · rintro ⟨R,p,q⟩
    obtain ⟨_,d⟩ := contract
    have g : problem∈FP := regular id_mem_FP id_mem_FP _ _
    have u : gap ≤ₚ bodyᶜ :=
      ⟨_,mem_FP_pair g (mem_FP_comp g p),fun x => on_failure q x⟩
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (reduceSAT.mem_P (u.mem_P (P_compl d.cheap)))
  intro eq
  obtain ⟨R,r,h⟩ := Pick.only_series.mpr eq
  exact ⟨R,r,fun x t => (h (scale x x) (showBits x x true true)
    ((printed x x).2.1 true true).2.1 t).2⟩

theorem charge_split (x y : Bits) (u : ¬safe x y true true) :
    let n := scale x y
    let s := showBits x y
    Pick.page n∈Shore.Q ∧
    safe x y true false ∧ safe x y false true ∧ safe x y false false ∧
    (s true false).length=(s true true).length ∧
    (s false true).length=(s true true).length ∧ (s true true).length≤(Pick.page n).length^3 ∧
    ∃ t, ∃ f : Bool → Bits, Function.Injective f ∧ ∀ b, echo n t b (f b) ∧
      rawTest (Pick.page n) (s true true) (f b)≠[true] := by
  obtain ⟨k,j,_,_⟩ := printed x y
  obtain ⟨a,b⟩ := typed x y
  obtain ⟨t,p,q,v⟩ := (joined a b).mp u
  exact ⟨k,(j _ _).2.2.2 rfl,(j _ _).2.2.2 rfl,(j _ _).2.2.2 rfl,
    (j _ _).2.2.1,(j _ _).2.2.1,(j _ _).2.1,t,fail_two a b p q v⟩

end
end KnotRoundTrip.Next.Shore.Blend
