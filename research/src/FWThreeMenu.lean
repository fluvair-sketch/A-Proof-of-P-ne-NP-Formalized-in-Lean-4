import FWShoreBound
import FWThreeFinal

/-! A finite family of alternative encodings can be selected AFTER
    seeing a group of demanded equalities.  In a successful response
    neither the encoding nor its auxiliary model has to be uniform over
    groups. Only the resulting dictionary is charged. -/
namespace FinalWeave.Three
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open FinalWeave.ShoreGuard
open Pairs (Input)
open PNP.Replay (Book Slot Accurate)
open PNP.Weaving (Supply)
open BarrierRoundTrip
open scoped Classical
noncomputable section
variable {j l b q : ℕ} {A : TM j} {g : Bits → Bits} {d : Gate}
abbrev Menu := Finset Features

def limit (P : CoastlineQ.Quant.Packet) (M : Menu) := ∑ e ∈ M, (6 * number P e + 1)
def demands (P : CoastlineQ.Quant.Packet) (M : Menu) := M.biUnion (joins P)
def responds (P : CoastlineQ.Quant.Packet) (M : Menu) :=
  ∀ T ⊆ demands P M, T.card ≤ limit P M →
    ∃ e ∈ M, ∃ V, ShoreGuard.sound P (T ∩ joins P e) V

theorem combined (P : CoastlineQ.Quant.Packet) (M : Menu)
    (fails : ∀ e∈M, ¬safe P (joins P e)) :
    ∃ T ⊆ demands P M, T.card ≤ limit P M ∧
      ∀ e∈M, ¬safe P (T ∩ joins P e) := by
  induction M using Finset.induction_on with
  | empty => exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  | @insert e M fresh ih =>
    obtain ⟨T,sub,cap,old⟩ := ih (fun f m => fails f (Finset.mem_insert_of_mem m))
    have h := fails e (Finset.mem_insert_self ..)
    rw [small_groups] at h
    push Not at h
    obtain ⟨U,inc,num,bad⟩ := h
    refine ⟨U∪T,?_,?_,?_⟩
    · rw [demands,Finset.biUnion_insert]
      exact Finset.union_subset_union inc sub
    · rw [limit,Finset.sum_insert fresh]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add num cap)
    intro f hf good
    rcases Finset.mem_insert.mp hf with rfl|m
    · exact bad (weaken (Finset.subset_inter Finset.subset_union_left inc) good)
    exact old f m (weaken (Finset.inter_subset_inter
      Finset.subset_union_right (Finset.Subset.refl _)) good)

theorem adapt (P : CoastlineQ.Quant.Packet) (M : Menu) :
    responds P M ↔ ∃ e∈M, safe P (joins P e) := by
  constructor
  · intro ans
    by_contra! fail
    obtain ⟨T,sub,num,none⟩ := combined P M fail
    obtain ⟨e,h,V,s⟩ := ans T sub num
    exact none e h (feasible.mpr ⟨V,s⟩)
  rintro ⟨e,h,good⟩ T _ _
  exact ⟨e,h,feasible.mp (weaken Finset.inter_subset_right good)⟩

def available (A : TM j) (l : ℕ) :=
  ∃ M : Menu, (∀ e∈M, priced A l e) ∧ responds (Select.packet A l) M

theorem to_code (h : available A l) : Shore.page A l ∈ Shore.Q := by
  obtain ⟨M,fee,ans⟩ := h
  obtain ⟨e,m,ok⟩ := (adapt _ _).mp ans
  exact finished (fee e m) ok

/-- The single set of obstacles defeats arbitrary switching within M.
    No correctness of the source machine is required here. -/
theorem counterset (no : Shore.page A l∉Shore.Q) (M : Menu)
    (price : ∀ e∈M, priced A l e) :
    let P := Select.packet A l
    ∃ T ⊆ demands P M, T.card ≤ limit P M ∧
      ∀ e∈M, ¬safe P (T ∩ joins P e) :=
  combined _ M (fun e m ok => no (finished (price e m) ok))

theorem Test.three_ways (t : Test) (built : ∀ x, Thread.Built x (g x))
    (reliable : ∀ x, Plain.sound x (g x) (d x)) (wide : 3≤t.exponent)
    (shortTag : b<t.exponent) (tag : Input t.exponent → Input b)
    (e : Input t.exponent ≃ Slot t.exponent) (u : Book t.exponent)
    (bits : 4*t.exponent≤q) (ok : Accurate u q)
    (handoff : ∀ x z v, Mask.Corner u tag e x z v →
      t.challenge d e x z v → available t.machine t.pad) :
    t.Result g d u q := by
  by_contra fail
  obtain ⟨⟨x,z,v,c,h⟩,_⟩ := t.remaining built reliable wide shortTag tag e u bits ok fail
  exact fail (.inr (.inr (to_code (handoff _ _ _ c h))))

def localBridge :=
  ∀ (s : Supply) (g : Bits → Bits) (d : Gate), g∈FP →
    (∀ x, Thread.Built x (g x)) → ExactGate g d →
    ∃ (j : ℕ) (A : TM j) (l : ℕ), scene s 1 d A l ∧ available A l

theorem local_strength : localBridge ↔ Complexity.P ≠ Complexity.NP := by
  constructor
  · intro solve eq
    obtain ⟨s⟩ := PNP.ArithmeticTransfer.supply_of_collapse eq
    obtain ⟨g,fp,b⟩ := Thread.build
    obtain ⟨d,fast,price⟩ := (Plain.precise_iff fp b).mpr eq
    obtain ⟨j,A,l,h,c⟩ := solve s g d fp b ⟨fast,price⟩
    exact Shore.no h.1 (to_code c)
  exact fun sep s => (sep (CoastlineQ.Own.Source.supply ⟨s⟩)).elim

theorem common_obstacle (s : Supply) (N : ℕ) (built : ∀ x, Thread.Built x (g x))
    (cheap : ExactGate g d) :
    ∃ (j : ℕ) (A : TM j) (l : ℕ), scene s N d A l ∧
      ∀ M : Menu, (∀ e∈M, priced A l e) →
      let P := Select.packet A l
      ∃ T ⊆ demands P M, T.card ≤ limit P M ∧
        ∀ e∈M, ¬safe P (T ∩ joins P e) := by
  obtain ⟨j,A,l,h,_⟩ := simultaneous s N built cheap
  exact ⟨j,A,l,h,counterset (Shore.no h.1)⟩

end
end FinalWeave.Three
#print axioms FinalWeave.Three.adapt
#print axioms FinalWeave.Three.to_code
#print axioms FinalWeave.Three.Test.three_ways
#print axioms FinalWeave.Three.local_strength
#print axioms FinalWeave.Three.common_obstacle
