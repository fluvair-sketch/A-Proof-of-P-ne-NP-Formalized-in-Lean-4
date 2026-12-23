import OwnCubePressShortlist

/-! The minimum number of misses on the satisfiable diagonal,
allowing arbitrary code and a public prefix but fixing the early
tag budget. Both strategies satisfy the global batch protection
conditions. The upper strategy may depend on the selected E and b. -/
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
open PNP.Transfer (Reader)
open _root_.Weave.Anchored (Rows Accepts)
open Binary (code BlindAt)
variable {u b E : ℕ} {U : Rows}

def Isolated (S : Finset (Input E)) (tag : Input E → Input b) :=
  ∀ i∈S, ∀ j, tag i=tag j → i=j

theorem small_table {S : Finset (Input E)} (le : S.card+1≤2^b) :
    ∃ tag : Input E → Input b, Isolated S tag := by
  have size : Fintype.card (Option (↥S))≤Fintype.card (Input b) := by
    rw [Fintype.card_option,Fintype.card_coe]
    simpa [Input] using le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  let tag (i : Input E) := if h : i∈S then f (some ⟨i,h⟩) else f none
  refine ⟨tag,fun i hi j same => ?_⟩
  by_cases hj : j∈S
  · simp only [tag,dite_eq_left hi,dite_eq_left hj] at same
    exact congrArg Subtype.val (Option.some.inj (f.injective same))
  simp only [tag,dite_eq_left hi,dite_eq_right hj] at same
  have impossible := f.injective same
  contradiction

theorem largest (E b : ℕ) :
    ∃ (S : Finset (Input E)) (tag : Input E → Input b),
      Isolated S tag ∧ (Sᶜ).card=lowerCost E b := by
  by_cases h : b<E
  · have room : 2^b-1≤(Finset.univ : Finset (Input E)).card := by
      simp only [Finset.card_univ,Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      exact (Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) h.le)
    obtain ⟨S,_,size⟩ := Finset.exists_subset_card_eq room
    have huge := Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) h
    have plus := Nat.two_pow_pos b
    obtain ⟨tag,ok⟩ := small_table (S:=S) (b:=b) (by omega)
    refine ⟨S,tag,ok,?_⟩
    have n := Finset.card_add_card_compl S
    simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at n
    rw [lowerCost,ite_eq_left h]
    omega
  have fit : Fintype.card (Input E)≤Fintype.card (Input b) := by
    simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) (not_lt.mp h)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le fit
  exact ⟨Finset.univ,g,fun _ _ _ same => g.injective same,by simp [lowerCost,h]⟩

theorem build (L : Layout) (legal : Accepts U) (E b : ℕ) :
    ∃ r : Reader, side L U r true ∧ Tags r E b ∧
      (losses E always r).card=lowerCost E b := by
  obtain ⟨S,tag,isolated,cost⟩ := largest E b
  obtain ⟨r,ok,behaves⟩ := printer L legal S
  refine ⟨r,ok,⟨tag,fun i j t eq _ => Bool.eq_iff_iff.mpr ?_⟩,?_⟩
  · rw [behaves,behaves]
    constructor
    · rintro ⟨hit,yes⟩
      rwa [←isolated i hit j eq,and_iff_right hit]
    rintro ⟨hit,yes⟩
    rwa [←isolated j hit i eq.symm,and_iff_right hit]
  have set : losses E always r=Sᶜ := by
    ext i
    simp only [losses,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
    change true≠answer r (code i i) ↔ _
    rw [ne_comm,Ne,behaves,and_iff_left rfl]
  rw [set];exact cost

def Prices (L : Layout) (U : Rows) (E b : ℕ) :=
  {d : ℕ | ∃ a r : Reader, side L U a false ∧ side L U r true ∧ Tags r E b ∧
    (losses E a r).card=d}

theorem minimum (blind : BlindAt u) (legal : Accepts U) (L : Layout) (b : ℕ) :
    IsLeast (Prices L U (3*u) b) (lowerCost (3*u) b) := by
  obtain ⟨r,right,tag,price⟩ := build L legal (3*u) b
  refine ⟨⟨always,r,(positive L legal).mpr (fun _ _ => rfl),right,tag,price⟩,?_⟩
  rintro _ ⟨a,r,left,right,paid,rfl⟩
  exact lower_bound blind legal left right paid

theorem sample (legal : Accepts U) (L : Layout) :
    IsLeast (Prices L U 3 0) 8 ∧ IsLeast (Prices L U 3 1) 7 ∧
    IsLeast (Prices L U 3 2) 5 ∧ IsLeast (Prices L U 3 3) 0 := by
  exact ⟨minimum Binary.eight legal L 0,minimum Binary.eight legal L 1,
    minimum Binary.eight legal L 2,minimum Binary.eight legal L 3⟩
end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.largest
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.build
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.minimum
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.sample
