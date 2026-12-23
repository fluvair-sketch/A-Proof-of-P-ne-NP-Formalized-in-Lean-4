import OwnCubeRefundWeave

/-! Classify the prefixes by the points tested so far. Each class
splits at most once when one more comparison is read. The increase
in class count is the number of old classes with both children. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

namespace WeaveBack
variable {p : Bits} {n E : ℕ} (s : Supply) (P : Pairs p n)
  (f : Slot E → Input n) (b : Fin (4*E) → Fin n)

abbrev Key := Finset ℕ
def key (k : ℕ) (i : Slot E) : Key := (Finset.range k).filter fun j => sample s P f b j i=true
def groups (k : ℕ) := Finset.univ.image (key s P f b k)
def tag (k : ℕ) (i : Slot E) := (key s P f b k i,sample s P f b k i)
def tags (k : ℕ) := Finset.univ.image (tag s P f b k)
def side (k : ℕ) (v : Bool) := (tags s P f b k).filter (fun x => x.2=v)
def trunk (k : ℕ) (v : Bool) := (side s P f b k v).image Prod.fst
def forks (k : ℕ) := trunk s P f b k false ∩ trunk s P f b k true

local notation "F" => key s P f b
local notation "B" => sample s P f b

theorem agree (k : ℕ) (i j : Slot E) :
    F k i=F k j ↔ ∀ a<k, B a i=B a j := by
  constructor
  · intro same a lt
    have h := Finset.ext_iff.mp same a
    simp only [key,Finset.mem_filter,Finset.mem_range,lt,true_and] at h
    exact Bool.eq_iff_iff.mpr h
  intro h
  ext a
  simp only [key,Finset.mem_filter,Finset.mem_range]
  exact and_congr_right (fun lt => by rw [h a lt])

theorem matching (k : ℕ) (i j : Slot E) :
    state s P f b k i j=if F k i=F k j then 1 else 0 := by
  rw [state,Matrix.of_apply]
  by_cases same : F k i=F k j
  · rw [ite_eq_left same]
    apply Finset.prod_eq_one
    intro l m
    exact ite_eq_left ((agree s P f b k i j).mp same l (Finset.mem_range.mp m))
  rw [ite_eq_right same]
  have diff := mt (agree s P f b k i j).mpr same
  push Not at diff
  obtain ⟨l,lt,ne⟩ := diff
  exact Finset.prod_eq_zero (Finset.mem_range.mpr lt) (show stage s P f b l i j=0 from ite_eq_right ne)

theorem loss_at (k : ℕ) (i j : Slot E) :
    lost s P f b k i j=if F k i=F k j ∧ B k i≠B k j then 1 else 0 := by
  simp only [lost,pointwise,Matrix.of_apply,Matrix.sub_apply,allOn,matching,stage]
  by_cases a : F k i=F k j <;> by_cases c : B k i=B k j <;> simp [a,c]

theorem displayed (k : ℕ) (i j : Slot E) :
    F (k+1) i=F (k+1) j ↔ tag s P f b k i=tag s P f b k j := by
  rw [agree,tag,tag,Prod.mk.injEq,agree]
  constructor
  · intro all
    exact ⟨fun a l => all _ (by omega),all _ (by omega)⟩
  rintro ⟨early,last⟩ a l
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with h|rfl
  · exact early _ h
  exact last

theorem group_count (k : ℕ) : (groups s P f b (k+1)).card=(tags s P f b k).card := by
  let read (a : Key) := (a.erase k,decide (k∈a))
  have eq (i) : read (F (k+1) i)=tag s P f b k i := by
    apply Prod.ext
    · change (F (k+1) i).erase k=F k i
      ext a
      simp only [key,Finset.mem_erase,Finset.mem_filter,Finset.mem_range]
      grind
    change decide (k∈F (k+1) i)=B k i
    simp [key]
  have one : Set.InjOn read ↑(groups s P f b (k+1)) := by
    intro _ x _ y h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp x
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp y
    rw [eq,eq] at h
    exact (displayed s P f b k i j).mpr h
  rw [←Finset.card_image_of_injOn one,groups,Finset.image_image,tags]
  simp only [Function.comp_def,eq]

theorem branch_count (k : ℕ) (v : Bool) :
    (trunk s P f b k v).card=(side s P f b k v).card := by
  apply Finset.card_image_of_injOn
  intro i a j b same
  exact Prod.ext same ((Finset.mem_filter.mp a).2.trans (Finset.mem_filter.mp b).2.symm)

theorem grow (k : ℕ) :
    (groups s P f b (k+1)).card=(groups s P f b k).card+(forks s P f b k).card := by
  have partition : side s P f b k false ∪ side s P f b k true=tags s P f b k := by
    ext r
    cases e : r.2 <;> simp [side,e]
  have apart : Disjoint (side s P f b k false) (side s P f b k true) := by
    exact Finset.disjoint_left.mpr fun _ h g => Bool.false_ne_true
      ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp g).2)
  have union : trunk s P f b k false ∪ trunk s P f b k true=groups s P f b k := by
    rw [trunk,trunk,←Finset.image_union,partition,tags,Finset.image_image,groups]
    rfl
  have count := Finset.card_union_add_card_inter (trunk s P f b k false) (trunk s P f b k true)
  rw [union,branch_count,branch_count,←Finset.card_union_of_disjoint apart,partition] at count
  rw [group_count,forks]
  exact count.symm
end WeaveBack

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.matching
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.loss_at
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.grow
