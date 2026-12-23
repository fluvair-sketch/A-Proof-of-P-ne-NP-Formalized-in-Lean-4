import PNPBlueprint.SingleClockForbiddenDangerFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity

private theorem bitEquivFP {a b : List Bool → Bool}
    (ha : FPPred (fun z => a z = true)) (hb : FPPred (fun z => b z = true)) :
    FPPred (fun z => a z = b z) := by
  apply ((ha.and hb).or (ha.not.and hb.not)).of_iff
  intro z
  cases a z <;> cases b z <;> decide

private theorem wordEquivFP {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred (fun z => a z = b z) := by
  have hlen := FPPred.eq (UnaryFn.length ha) (UnaryFn.length hb)
  have hbit := bitEquivFP (FPPred.getBit (mem_FP_comp pairFst_mem_FP ha) UnaryFn.index)
    (FPPred.getBit (mem_FP_comp pairFst_mem_FP hb) UnaryFn.index)
  apply (hlen.and (hbit.forall_lt (UnaryFn.length ha))).of_iff
  intro z
  constructor
  · rintro ⟨hLen,h⟩
    apply List.ext_get hLen
    intro i hi hj
    have he := h i hi
    change (a z)[i] = (b z)[i]
    simpa only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,
      List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using he
  · intro he
    exact ⟨congrArg List.length he, fun i hi => by simp [he]⟩

def literalAddressBits (w i : Nat) (row : List Bool) : List Bool :=
  (row.drop (forbidAddrOffset w i+1)).take w

def literalAddressSame (w i j : Nat) (row : List Bool) : Prop :=
  row[forbidAddrOffset w i]?.getD false = row[forbidAddrOffset w j]?.getD false ∧
  literalAddressBits w i row = literalAddressBits w j row

def rawForbidDistinct (z : List Bool) : Prop :=
  ∀ i < rawForbidK z, ∀ j < rawForbidK z,
    i = j ∨ ¬ literalAddressSame (rawForbidWidth z) i j (rawForbidRow z)

theorem rawForbidDistinct_FP : FPPred rawForbidDistinct := by
  let owner := fun z => pairFst (pairFst z)
  let w := fun z => rawForbidWidth (owner z)
  let i := fun z => (pairSnd (pairFst z)).length
  let j := fun z : List Bool => (pairSnd z).length
  let row := fun z => rawForbidRow (owner z)
  have ho : owner ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hw0 : UnaryFn rawForbidWidth :=
    UnaryFn.length (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
  have hw : UnaryFn w := hw0.lift.lift
  have hk0 : UnaryFn rawForbidK :=
    UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  have hi : UnaryFn i := UnaryFn.index.lift
  have hj : UnaryFn j := UnaryFn.index
  have hr0 : rawForbidRow ∈ FP := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have hr' := mem_FP_comp ho hr0
  have hr : row ∈ FP := hr'
  have hoff (q : List Bool → Nat) (hq : UnaryFn q) :
      UnaryFn (fun z => forbidAddrOffset (w z) (q z)) :=
    (((UnaryFn.const 2).add ((UnaryFn.const 5).mul hw)).add
      (hq.mul (hw.add (UnaryFn.const 1))))
  have htag := bitEquivFP (FPPred.getBit hr (hoff i hi)) (FPPred.getBit hr (hoff j hj))
  have hcoords := wordEquivFP
    (take_mem_FP (drop_mem_FP hr ((hoff i hi).add (UnaryFn.const 1))) hw)
    (take_mem_FP (drop_mem_FP hr ((hoff j hj).add (UnaryFn.const 1))) hw)
  have hp : FPPred (fun z => i z = j z ∨ ¬ literalAddressSame (w z) (i z) (j z) (row z)) :=
    (FPPred.eq hi hj).or (htag.and hcoords).not
  apply ((hp.forall_lt hk0.lift).forall_lt hk0).of_iff
  intro z
  simp [owner,w,i,j,row,rawForbidDistinct]

theorem literalAddressSame_iff_decoded {k w : Nat} {Q : Type}
    (state : Nat → Option Q) (row : List Bool)
    (t : Nat) (m : Meta Q) (a : Fin k → Writable) (v : Fin k → Γ)
    (hd : decodeTrialBits w state row = some (.forbid t m a v))
    (hlen : row.length = trialBitLength k w) (i j : Fin k) :
    literalAddressSame w i.val j.val row ↔ a i = a j := by
  have hlenOf (q : Fin k) : (literalAddressBits w q.val row).length = w := by
    have hM : (q.val+1)*(w+1) ≤ k*(w+1) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hM
    simp only [literalAddressBits,forbidAddrOffset, List.length_take,List.length_drop,
      hlen,trialBitLength]
    omega
  obtain ⟨haddr,_⟩ := decodeTrialBits_forbid_fields state row t m a v hd
  rw [haddr i,haddr j]
  unfold literalAddressSame
  change (_ = _ ∧ literalAddressBits w i.val row = literalAddressBits w j.val row) ↔
    (if _ then Writable.out (Nat.fromBits (literalAddressBits w i.val row))
     else Writable.work (Nat.fromBits (literalAddressBits w i.val row))) =
    (if _ then Writable.out (Nat.fromBits (literalAddressBits w j.val row))
     else Writable.work (Nat.fromBits (literalAddressBits w j.val row)))
  have heq : Nat.fromBits (literalAddressBits w i.val row) =
      Nat.fromBits (literalAddressBits w j.val row) ↔
      literalAddressBits w i.val row = literalAddressBits w j.val row :=
    ⟨Nat.fromBits_inj_of_length_eq ((hlenOf i).trans (hlenOf j).symm), congrArg Nat.fromBits⟩
  change (_ = _ ∧ literalAddressBits w i.val row = literalAddressBits w j.val row) ↔
    (if row[forbidAddrOffset w i.val]?.getD false then Writable.out (Nat.fromBits (literalAddressBits w i.val row))
     else Writable.work (Nat.fromBits (literalAddressBits w i.val row))) =
    (if row[forbidAddrOffset w j.val]?.getD false then Writable.out (Nat.fromBits (literalAddressBits w j.val row))
     else Writable.work (Nat.fromBits (literalAddressBits w j.val row)))
  cases hi : row[forbidAddrOffset w i.val]?.getD false <;>
    cases hj : row[forbidAddrOffset w j.val]?.getD false <;> simp [hi,hj,heq]

theorem literalForbidDistinct_iff_injective {k w : Nat} {Q : Type}
    (state : Nat → Option Q) (row : List Bool)
    (t : Nat) (m : Meta Q) (a : Fin k → Writable) (v : Fin k → Γ)
    (hd : decodeTrialBits w state row = some (.forbid t m a v)) :
    (∀ i < k, ∀ j < k, i = j ∨ ¬ literalAddressSame w i j row) ↔
      Function.Injective a := by
  have hlen : row.length = trialBitLength k w := by
    by_contra hn
    simp [decodeTrialBits,hn] at hd
  constructor
  · intro h i j he
    rcases h i.val i.isLt j.val j.isLt with hEq|hBad
    · exact Fin.ext hEq
    · exact False.elim (hBad ((literalAddressSame_iff_decoded state row t m a v hd hlen i j).mpr he))
  · intro h i hi j hj
    by_cases e : i = j
    · exact Or.inl e
    · right
      intro he
      exact e (congrArg Fin.val (h
        ((literalAddressSame_iff_decoded state row t m a v hd hlen ⟨i,hi⟩ ⟨j,hj⟩).mp he)))

#print axioms literalForbidDistinct_iff_injective
#print axioms rawForbidDistinct_FP
#print axioms literalAddressSame_iff_decoded
end PNPBlueprint.FixedAlternation.NativeSafety
