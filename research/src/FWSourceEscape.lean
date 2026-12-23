import FWSourceView

/-! At K >= 4, the equal-cut decoder has room for an extra answer
    on a genuine nonzero path. The path may be assigned to the extra
    input. There is no claim that a particular external program does so. -/
namespace FinalWeave.SourceView
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open Pairs (Input)
open SquareMask (Idx probe cut depth depth_lt depth_onto block_id position position_inj)
open scoped Classical
noncomputable section
variable {E a b h w j l : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} (r : Record q A l B)

def free_branch (h b : ℕ) (row : Idx E → Bits) (fresh : Bits) :=
  ∃ (times : Fin h → ℕ) (hist : Idx E → Input h) (tag : Idx E → Input b)
    (read : Input h → Input b → Bits) (z : Idx E) (v : Input b),
    (∀ x k, hist x k = probe r (SquareMask.index E x) (times k)) ∧
    (∀ x, read (hist x) (tag x) = row x) ∧
    hist z = (fun _ => true) ∧ hist z ≠ (fun _ => false) ∧ read (hist z) v=fresh

private theorem space (wide : 0<E) (pos : 0<w) (many : 2≤h)
    (size : 2^E=(h+1)*w) (cap : 2^E*w≤2^b) (row : Idx E → Bits) (fresh : Bits) :
    free_branch r h b row fresh := by
  have split (k : Fin h) : ∃ t, ∀ i, i∈Press.opened r t ↔ depth r i<(k.val+1)*w := by
    apply cut r wide _ (Nat.mul_pos (Nat.succ_pos _) pos)
    exact (Nat.mul_le_mul_right w (Nat.succ_le_succ k.isLt.le)).trans_eq size.symm
  choose times law using split
  let e := SquareMask.index E
  let hist := fun x : Idx E => (fun k : Fin h => probe r (e x) (times k))
  have spec (x : Idx E) (k : Fin h) : hist x k =
      (decide (depth r (e x).1 < (k.val+1)*w) ^^ decide (depth r (e x).2 < (k.val+1)*w)) := by
    simp only [hist,probe,SquareMask.bit_eq,law]
  have card : Fintype.card (Slot E × Fin w) ≤ Fintype.card (Input b) := by
    simpa [Slot,Input] using cap
  obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le card
  let tag := fun x : Idx E => encode ((e x).1,(⟨depth r (e x).2 % w,Nat.mod_lt _ pos⟩ : Fin w))
  let msg := fun x => (hist x,tag x)
  have inj : Function.Injective msg := by
    intro x y eq
    have same : hist x=hist y := congrArg Prod.fst eq
    have result := encode.injective (show tag x=tag y from congrArg Prod.snd eq)
    have first : (e x).1=(e y).1 := (Prod.mk.inj result).1
    let i := depth r (e x).2
    let j := depth r (e y).2
    have mods : i%w=j%w := congrArg Fin.val (Prod.mk.inj result).2
    have law' (k : Fin h) : i<(k.val+1)*w ↔ j<(k.val+1)*w := by
      have bits := congrFun same k
      rw [spec,spec,first] at bits
      have p := (by decide : ∀ x y z : Bool, (x ^^ y)=(x ^^ z) → y=z) _ _ _ bits
      exact ⟨fun z => of_decide_eq_true (p.symm.trans (decide_eq_true z)),
        fun z => of_decide_eq_true (p.trans (decide_eq_true z))⟩
    have quo := block_id (i:=i) (j:=j) pos ((depth_lt r _).trans_eq size)
      ((depth_lt r _).trans_eq size) law'
    have decomp := Nat.mod_add_div i w
    rw [mods,quo,Nat.mod_add_div] at decomp
    exact e.injective (Prod.ext first (position_inj r (Fin.ext decomp.symm)))
  have space : h*w<2^E := by rw [size,Nat.succ_mul];omega
  have len : w<2^E := by
    have le := Nat.mul_le_mul_right w many
    omega
  obtain ⟨i,hi⟩ := depth_onto r wide 0 (Nat.two_pow_pos _)
  obtain ⟨j,hj⟩ := depth_onto r wide (h*w) space
  obtain ⟨mid,hm⟩ := depth_onto r wide w len
  let z := e.symm (i,j)
  let v := encode (mid,(⟨0,pos⟩ : Fin w))
  have ones : hist z = fun _ => true := by
    funext k
    have upper := Nat.mul_le_mul_right w k.isLt
    have lower := Nat.mul_pos (Nat.succ_pos k.val) pos
    rw [spec,show e z=(i,j) from e.apply_symm_apply _,hi,hj,
      decide_eq_true lower,decide_eq_false (not_lt.mpr upper)]
    rfl
  have miss (x) : msg x ≠ (hist z,v) := by
    intro hit
    have same : hist x=hist z := congrArg Prod.fst hit
    have first : (e x).1=mid :=
      (Prod.mk.inj (encode.injective (show tag x=v from congrArg Prod.snd hit))).1
    have at0 := congrFun (same.trans ones) (⟨0,by omega⟩ : Fin h)
    have at1 := congrFun (same.trans ones) (⟨1,by omega⟩ : Fin h)
    rw [spec,first,hm] at at0 at1
    let k := depth r (e x).2
    change (decide (w<1*w) ^^ decide (k<1*w))=true at at0
    change (decide (w<2*w) ^^ decide (k<2*w))=true at at1
    have start : k<w := by simpa using at0
    simp [show w<2*w by omega,show k<2*w by omega] at at1
  let read := fun y t => if (y,t)=(hist z,v) then fresh else Function.extend msg row (fun _ => []) (y,t)
  refine ⟨times,hist,tag,read,z,v,fun _ _ => rfl,fun x => ?_,ones,?_,?_⟩
  · change (if msg x=(hist z,v) then fresh else Function.extend msg row (fun _ => []) (msg x))=_
    rw [ite_eq_right (miss x),inj.extend_apply]
  · intro eq
    exact Bool.false_ne_true (congrFun (eq.symm.trans ones) ⟨0,by omega⟩)
  exact ite_eq_left rfl

theorem nonzero (few : a≤E) (atleast : 2≤a) (row : Idx E → Bits) (fresh : Bits) :
    free_branch r (2^a-1) (2*E-a) row fresh := by
  have le : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) atleast
  apply space r (by omega) (Nat.two_pow_pos (E-a)) (by omega)
  · rw [Nat.sub_add_cancel (Nat.two_pow_pos _),←pow_add,Nat.add_sub_of_le few]
  rw [←pow_add,show E+(E-a)=2*E-a by omega]

end
end FinalWeave.SourceView
#print axioms FinalWeave.SourceView.nonzero
