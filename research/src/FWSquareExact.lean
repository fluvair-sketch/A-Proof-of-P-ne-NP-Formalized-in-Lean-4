import FWSquareQuery

/-! Achievability on the same clock by asking all equal-block cuts.
    The tag stores the first slot and the residue of the second depth.
    This is an information theorem, not a bound on the original program. -/
namespace FinalWeave.SquareMask
open Complexity CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open Pairs (Input)
open SquareInfo (Recover)
open scoped Classical
noncomputable section
variable {E j l h w b a : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} (r : Record q A l B)

theorem block_id {i j : ℕ} (pos : 0<w)
    (hi : i<(h+1)*w) (hj : j<(h+1)*w)
    (seen : ∀ k : Fin h, (i<(k.val+1)*w ↔ j<(k.val+1)*w)) : i/w=j/w := by
  have a := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have d := (Nat.div_lt_iff_lt_mul pos).mpr hj
  have cut (k : Fin h) : i/w<k.val+1 ↔ j/w<k.val+1 := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.div_lt_iff_lt_mul pos]
    exact seen k
  rcases lt_trichotomy (i/w) (j/w) with lt|eq|gt
  · have bad := (cut ⟨i/w,by omega⟩).mp (Nat.lt_succ_self _)
    exact (lt.not_ge (Nat.le_of_lt_succ bad)).elim
  · exact eq
  have bad := (cut ⟨j/w,by omega⟩).mpr (Nat.lt_succ_self _)
  exact (gt.not_ge (Nat.le_of_lt_succ bad)).elim

theorem upper (wide : 0<E) (pos : 0<w) (size : 2^E=(h+1)*w)
    (cap : 2^E*w≤2^b) : protocol r h b := by
  have split (k : Fin h) : ∃ t, ∀ i, i∈Press.opened r t ↔ depth r i<(k.val+1)*w := by
    apply cut r wide _ (Nat.mul_pos (Nat.succ_pos _) pos)
    exact (Nat.mul_le_mul_right w (Nat.succ_le_succ k.isLt.le)).trans_eq size.symm
  choose times law using split
  let hist := fun x : Idx E => (fun k : Fin h => probe r (index E x) (times k))
  have card : Fintype.card (Slot E × Fin w) ≤ Fintype.card (Input b) := by
    simpa [Slot,Input] using cap
  obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le card
  let tag := fun x : Idx E => encode ((index E x).1,
    (⟨depth r (index E x).2 % w,Nat.mod_lt _ pos⟩ : Fin w))
  let msg := fun x => (hist x,tag x)
  have inj : Function.Injective msg := by
    intro x y eq
    have left : hist x=hist y := congrArg Prod.fst eq
    have right := encode.injective (show tag x=tag y from congrArg Prod.snd eq)
    have first : (index E x).1=(index E y).1 := (Prod.mk.inj right).1
    have modEq : depth r (index E x).2 % w=depth r (index E y).2 % w :=
      congrArg Fin.val (Prod.mk.inj right).2
    apply (index E).injective
    refine Prod.ext first (position_inj r ?_)
    apply Fin.ext
    let i := depth r (index E x).2
    let j := depth r (index E y).2
    have both (k : Fin h) : i<(k.val+1)*w ↔ j<(k.val+1)*w := by
      have bits := congrFun left k
      simp only [hist,probe,bit_eq,first,law k] at bits
      have same := (by decide : ∀ x y z : Bool, (x ^^ y)=(x ^^ z) → y=z) _ _ _ bits
      change decide (i<(k.val+1)*w)=decide (j<(k.val+1)*w) at same
      exact ⟨fun z => of_decide_eq_true (same.symm.trans (decide_eq_true z)),
        fun z => of_decide_eq_true (same.trans (decide_eq_true z))⟩
    have hi : i<(h+1)*w := (depth_lt r _).trans_eq size
    have hj : j<(h+1)*w := (depth_lt r _).trans_eq size
    have quot := block_id pos hi hj both
    change i=j
    change i%w=j%w at modEq
    have decomp := Nat.mod_add_div i w
    rw [modEq,quot,Nat.mod_add_div] at decomp
    exact decomp.symm
  let read := Function.extend msg id (fun _ => (⟨0,by positivity⟩ : Idx E))
  exact ⟨fun k _ => times k,hist,fun _ _ => rfl,tag,fun y z => read (y,z),
    fun x => inj.extend_apply _ _ x⟩

theorem sharp (wide : 0<E) (few : a≤E) :
    protocol r (2^a-1) b ↔ 2*E-a≤b := by
  have blocks : 2^a-1+1=2^a := Nat.sub_add_cancel (Nat.two_pow_pos _)
  constructor
  · intro works
    have bound := lower r works
    rw [blocks,←pow_mul,←pow_add] at bound
    have le := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp bound
    omega
  intro le
  apply upper r wide (Nat.two_pow_pos (E-a))
  · rw [blocks,←pow_add,Nat.add_sub_of_le few]
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end FinalWeave.SquareMask
#print axioms FinalWeave.SquareMask.block_id
#print axioms FinalWeave.SquareMask.upper
#print axioms FinalWeave.SquareMask.sharp
