import FWShoreMerge
import FWShoreFeature
import FWShoreStart

/-! Turn a quotient of the native local facts into one fully priced
    candidate. The input is a list of semantic features, not a previously
    correct short circuit. We charge the cheaper of the two label lists. -/
namespace FinalWeave.ShoreGuard
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open CoastlineQ CoastlineQ.Own Quant
open ShoreFeature (label gates)
open scoped Classical
noncomputable section

abbrev Features := List BoolFormula
def words (n : ℕ) : Finset Bits :=
  Finset.univ.image (fun x : Fin n → Bool => List.ofFn x)
theorem word_iff {x : Bits} {n : ℕ} : x∈words n ↔ x.length=n := by
  constructor
  · intro m
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp m
    exact List.length_ofFn
  intro eq
  subst n
  exact Finset.mem_image.mpr ⟨x.get,Finset.mem_univ _,List.ofFn_get x⟩

theorem words_bound (n : ℕ) : (words n).card≤2^n :=
  Finset.card_image_le.trans (by simp)

def joins (P : Packet) (e : Features) : Links :=
  let W := words (width P.w)
  (W ×ˢ W).filter (fun p => label e p.1 = label e p.2)

variable {P : Packet} {e : Features} {U : Set Bits} {x y : Bits}
theorem joined : (x,y) ∈ joins P e ↔
    x.length=width P.w ∧ y.length=width P.w ∧ label e x=label e y := by
  simp only [joins,Finset.mem_filter,Finset.mem_product,word_iff,and_assoc]

def labels (P : Packet) (e : Features) (U : Set Bits) : Finset Bits :=
  (words e.length).filter (fun b => ∃ x : Bits, x.length=width P.w ∧ x∈U ∧ label e x=b)

theorem label_iff (law : respects (joins P e) U) (len : x.length=width P.w) :
    label e x ∈ labels P e U ↔ x∈U := by
  constructor
  · intro h
    obtain ⟨y,l,ok,eq⟩ := (Finset.mem_filter.mp h).2
    exact (law (y,x) (joined.mpr ⟨l,len,eq⟩)).mp ok
  exact fun ok => Finset.mem_filter.mpr ⟨word_iff.mpr (ShoreFeature.label_length ..),
    x,len,ok,rfl⟩

def entries (P : Packet) (e : Features) (U : Set Bits) :=
  min (labels P e U).card (words e.length \ labels P e U).card

theorem sparse (law : respects (joins P e) U) :
    ∃ (T : Finset Bits) (neg : Bool), T.card=entries P e U ∧
      ∀ x : Bits, x.length=width P.w →
      (x∈U ↔ if neg then label e x ∉ T else label e x ∈ T) := by
  unfold entries
  cases le_total (labels P e U).card (words e.length \ labels P e U).card with
  | inl small =>
    exact ⟨labels P e U,false,(min_eq_left small).symm,fun _ l => (label_iff law l).symm⟩
  | inr small =>
    refine ⟨words e.length \ labels P e U,true,(min_eq_right small).symm,fun z l => ?_⟩
    have mem : label e z ∈ words e.length := word_iff.mpr (ShoreFeature.label_length ..)
    simp only [ite_true,Finset.mem_sdiff,mem,true_and,not_not,label_iff law l]

theorem half (P : Packet) (e : Features) (U : Set Bits) :
    2 * entries P e U ≤ 2^e.length := by
  have inc : labels P e U ⊆ words e.length := Finset.filter_subset .. 
  have eq := Finset.card_sdiff_add_card_eq_card inc
  have cap := words_bound e.length
  unfold entries
  omega

def bill (P : Packet) (e : Features) (U : Set Bits) :=
  Coast.Table.price (width P.w) (gates e (entries P e U))
def ceiling (P : Packet) (e : Features) :=
  Coast.Table.price (width P.w) (gates e (2^e.length / 2))
def legal (P : Packet) (e : Features) := ∀ F∈e, Groups.legal (width P.w) F

theorem bill_le (P : Packet) (e : Features) (U : Set Bits) : bill P e U ≤ ceiling P e := by
  have count := half P e U
  exact Coast.Table.mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega :
    entries P e U ≤ 2^e.length / 2)) _)

variable {k : ℕ} {A : TM k} {l : ℕ}

theorem produce (A : TM k) (l : ℕ) (e : Features) (U : Set Bits)
    (ok : legal (Select.packet A l) e)
    (rule : sound (Select.packet A l) (joins (Select.packet A l) e) U) :
    ∃ C : RawCircuit, C.WellFormed (width (Select.packet A l).w) ∧
      C.encode.length ≤ bill (Select.packet A l) e U ∧
      Crossing.Full (Shore.page A l) C.encode := by
  let P := Select.packet A l
  obtain ⟨T,neg,count,law⟩ := sparse rule.2.1
  have pos : 0 < width P.w := by unfold width; omega
  obtain ⟨C,wf,_,price,exactC⟩ := ShoreFeature.compile pos e ok U T neg law
  rw [count] at price
  exact ⟨C,wf,price,(native A l C U wf exactC).mpr ⟨rule.1,rule.2.2⟩⟩

theorem settle (A : TM k) (l : ℕ) (e : Features) (U : Set Bits)
    (ok : legal (Select.packet A l) e)
    (rule : sound (Select.packet A l) (joins (Select.packet A l) e) U)
    (budget : bill (Select.packet A l) e U ≤ (Shore.page A l).length^3) :
    Shore.page A l ∈ Shore.Q := by
  obtain ⟨C,_,fee,full⟩ := produce A l e U ok rule
  exact (Shore.original _).mpr ⟨full.1,C.encode,fee.trans budget,full.2⟩

theorem natural (own : Shore.real A l) : safe (Select.packet A l) ∅ := by
  obtain ⟨V,g,d⟩ := start own
  exact feasible.mpr ⟨V,g,fun _ m => (Finset.notMem_empty _ m).elim,d⟩

/-- A safe source need not remain safe after quotienting. In the actual
    negative self-packet regime, every cheap dictionary has a forced split. -/
theorem unavoidable (own : Shore.real A l)
    (ok : legal (Select.packet A l) e)
    (budget : ceiling (Select.packet A l) e ≤ (Shore.page A l).length^3) :
    Pivot (Select.packet A l) (joins (Select.packet A l) e) := by
  apply (witness (natural own)).mp
  intro h
  obtain ⟨V,s⟩ := feasible.mp h
  exact Shore.no own (settle A l e V ok s ((bill_le ..).trans budget))

end
end FinalWeave.ShoreGuard
#print axioms FinalWeave.ShoreGuard.half
#print axioms FinalWeave.ShoreGuard.produce
#print axioms FinalWeave.ShoreGuard.settle
#print axioms FinalWeave.ShoreGuard.unavoidable
