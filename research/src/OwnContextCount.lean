import OwnLongWalk
import OwnFree

/-! Count equal-length free inputs with a prescribed physical OUT
context. Cell zero is the marker. Neither the fixed header nor the
last one bit contributes a coordinate of the free cube. -/
namespace CoastlineQ.Own.ContextCount
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native (Bits)
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (T : ℕ → ℕ) (n : ℕ)

def header := delimit (Cylinder.desc A) ++ Tag.payload A (Contest.elapsed A T n) []

def address (i : ℕ) := (header A T n).length + i + 1

theorem layout (y : Bits) : Contest.inputAt A T n y = header A T n ++ y ++ [true] := by
  have h := Contest.append A (Contest.elapsed A T n) [] y
  rw [List.nil_append] at h
  rw [Contest.inputAt,Cylinder.code,pair,h,header]
  simp only [List.append_assoc]

theorem output (x : Qualified A) : (packet A x).cfg.output.cells =
    (Tape.init (((family A).packet x).map Γ.ofBool)).cells := rfl

theorem address_inj : Function.Injective (address A T n) := by
  intro i k eq
  unfold address at eq
  omega

theorem free_cell (x : Qualified A) (y : Bits) (word : (family A).packet x = Contest.inputAt A T n y)
    (i : ℕ) (hi : i < y.length) :
    (packet A x).cfg.output.cells (address A T n i) = Γ.ofBool y[i] := by
  rw [output,word,layout,address,List.append_assoc,Tape.init_cells_succ,
    List.getElem?_map,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
  rfl

private theorem cube (s : ℕ) (y₀ : Bits) (len : y₀.length = s)
    (pos : ℕ → ℕ) (inj : Function.Injective pos) (S : Finset ℕ) :
    ∃ V : Finset Bits, V.card ≥ 2^(s-S.card) ∧ ∀ y ∈ V, y.length = s ∧
      ∀ i < s, pos i ∈ S → y[i]? = y₀[i]? := by
  let hit (i : Fin s) := pos i.val ∈ S
  let fixed := Finset.univ.filter hit
  let free := Finset.univ.filter (fun i => ¬ hit i)
  have cover : fixed.image (fun i => pos i.val) ⊆ S := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hi).2
  have small := Finset.card_le_card cover
  rw [Finset.card_image_of_injective _ (fun _ _ eq => Fin.ext (inj eq))] at small
  have split : fixed.card + free.card = s := by
    rw [show fixed.card + free.card = (Finset.univ : Finset (Fin s)).card from
      Finset.card_filter_add_card_filter_not hit,Finset.card_univ,Fintype.card_fin]
  let put (u : ↥free → Bool) (i : Fin s) :=
    if h : i ∈ free then u ⟨i,h⟩ else y₀[i.val]?.getD false
  let build (u : ↥free → Bool) := List.ofFn (put u)
  have unique : Function.Injective build := by
    intro a b eq
    have same : put a = put b := List.ofFn_injective eq
    funext i
    simpa only [put,dite_eq_left i.property] using congrFun same i.val
  refine ⟨Finset.univ.image build,?_,?_⟩
  · rw [Finset.card_image_of_injective _ unique,Finset.card_univ,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro y hy
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
  have size : (build u).length = s := List.length_ofFn
  refine ⟨size,?_⟩
  intro i l member
  have locked : (⟨i,l⟩ : Fin s) ∉ free :=
    fun h => (Finset.mem_filter.mp h).2 member
  rw [List.getElem?_eq_getElem (l.trans_eq size.symm),List.getElem?_eq_getElem (l.trans_eq len.symm)]
  simp only [build,List.getElem_ofFn,put,dite_eq_right locked,
    List.getElem?_eq_getElem (l.trans_eq len.symm),Option.getD_some]

private theorem same_cell (p : Bits) {s : ℕ} {y y₀ : Bits} (size : y.length = s) (len : y₀.length = s)
    {S : Finset ℕ} (fixed : ∀ i < s, p.length+i+1 ∈ S → y[i]? = y₀[i]?)
    (i : ℕ) (inside : i ∈ S) :
    (Tape.init ((p++y++[true]).map Γ.ofBool)).cells i =
    (Tape.init ((p++y₀++[true]).map Γ.ofBool)).cells i := by
  cases i with
  | zero => rw [Tape.init_cells_zero,Tape.init_cells_zero]
  | succ i =>
    rw [Tape.init_cells_succ,Tape.init_cells_succ,List.getElem?_map,List.getElem?_map,
      List.append_assoc,List.append_assoc]
    by_cases early : i < p.length
    · rw [List.getElem?_append_left early,List.getElem?_append_left early]
    have le := le_of_not_gt early
    rw [List.getElem?_append_right le,List.getElem?_append_right le]
    by_cases here : i-p.length < s
    · have addr : p.length+(i-p.length)+1 = i+1 := by omega
      rw [List.getElem?_append_left (here.trans_eq size.symm),
        List.getElem?_append_left (here.trans_eq len.symm),
        fixed _ here (by rw [addr]; exact inside)]
    rw [List.getElem?_append_right (show y.length ≤ i-p.length by omega),
      List.getElem?_append_right (show y₀.length ≤ i-p.length by omega),size,len]

theorem count (x₀ : Qualified A) (y₀ : Bits) (len : y₀.length = Contest.spare A T n)
    (base : (family A).packet x₀ = Contest.inputAt A T n y₀) (S : Finset ℕ) :
    ∃ V : Finset Bits, V.card ≥ 2^(Contest.spare A T n - S.card) ∧
      ∀ y ∈ V, y.length = Contest.spare A T n ∧
        ∀ x : Qualified A, (family A).packet x = Contest.inputAt A T n y →
          ∀ i ∈ S, (packet A x).cfg.output.cells i = (packet A x₀).cfg.output.cells i := by
  obtain ⟨V,big,agree⟩ := cube _ y₀ len (address A T n) (address_inj A T n) S
  refine ⟨V,big,fun y hy => ⟨(agree y hy).1,?_⟩⟩
  intro x word i inside
  rw [output,output,word,base,layout,layout]
  exact same_cell (header A T n) (agree y hy).1 len (agree y hy).2 i inside

end
end CoastlineQ.Own.ContextCount
#print axioms CoastlineQ.Own.ContextCount.layout
#print axioms CoastlineQ.Own.ContextCount.free_cell
#print axioms CoastlineQ.Own.ContextCount.count
