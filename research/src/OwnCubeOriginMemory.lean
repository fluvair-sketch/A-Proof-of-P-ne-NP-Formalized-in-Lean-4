import OwnCubeOriginSignal

/-! Actual collisions at the output of any chooser. We encode
the omitted spelling as well as the entire output, so the two
input menus must differ. All short answers on these menus are
interchangeable. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Bundle (pad stride padded)
variable {p c r : Bits} {T : Finset Bits} {I : Type} {g : I → Bits}
    (v : Variants p g T) (h : Classes p g)

theorem check_preserved (x : Choices p I) (m : r∈T) (fee : c.length≤p.length^3) :
    demand p c (v.change x r) ↔ demand p c r := by
  have eq := v.replay x {r} (Finset.singleton_subset_iff.mpr m)
  have mem : c∈cover p (({r} : Finset Bits).image (v.change x)) ↔ c∈cover p {r} := by
    rw [eq]
  simpa only [Finset.image_singleton,cover,Set.mem_ofPred_eq,Finset.mem_singleton,forall_eq,
    and_iff_right fee] using mem

include h in
theorem same_face (x y : Choices p I) (i : I) :
    cover p (face v x i)=cover p (face v y i) := by
  have sub (a b : Choices p I) : cover p (face v a i) ⊆ cover p (face v b i) := by
    intro d old
    refine ⟨old.1,fun z m => ?_⟩
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp m
    rw [v.image b] at mem
    obtain ⟨r,inT,rfl⟩ := Finset.mem_image.mp mem
    have other : v.change a r∈v.board a := by
      rw [v.image];exact Finset.mem_image_of_mem _ inT
    have ok := (common v h b i).2 _ m
    have again := (check_preserved v a inT (h.fee i)).mpr ((check_preserved v b inT (h.fee i)).mp ok)
    have different : v.change a r≠v.names a i := fun eq =>
      (missed.mp (slot_at v a i).2).2 (eq ▸ again)
    have pass := old.2 _ (Finset.mem_erase.mpr ⟨different,other⟩)
    exact (check_preserved v b inT old.1).mpr ((check_preserved v a inT old.1).mp pass)
  exact Set.Subset.antisymm (sub x y) (sub y x)

theorem sufficient {t K : ℕ} (valid : p∈Shore.dom) (big : 2≤t)
    (wide : K≤p.length) (cap : p.length^3≤K*t^2) :
    stride p+Shore.width p < header p*Fintype.card (Family t) := by
  have room := cap.trans (Nat.mul_le_mul_right (t^2) wide)
  have t4 : 4≤t^2 := Nat.pow_le_pow_left big 2
  have eq : 5*(2*p.length+3)*(t^2+1)=10*(p.length*t^2)+10*p.length+15*t^2+15 := by ring
  have le : p.length≤p.length*t^2 := Nat.le_mul_of_pos_right _ (by omega)
  rw [stride,header,OriginCut.count,Crossing.dim valid,trialBitLength]
  omega

variable [Fintype I]

include h in
theorem twin (big : stride p+Shore.width p<header p*Fintype.card I)
    (i : I) {D : Bits → Bits} (choice : Feedback.Native.chooses D) :
    ∃ x y : Choices p I,
      v.board x≠v.board y ∧ v.names x i=v.names y i ∧ face v x i≠face v y i ∧
      (face v x i).card=(face v y i).card ∧
      cover p (face v x i)=cover p (face v y i) ∧
      Feedback.Native.print D p (face v x i).toList =
        Feedback.Native.print D p (face v y i).toList := by
  let out (x) := Feedback.Native.print D p (face v x i).toList
  let msg (x) := (Feedback.Native.take (stride p) (pad p (out x)),
    Feedback.Native.take (Shore.width p) (v.names x i))
  have read (x) : pairFst (Feedback.Native.word (msg x).1) = out x := by
    have bound : (out x).length≤p.length^3 := (actual v h choice x i).1.1
    rw [show Feedback.Native.word (msg x).1=pad p (out x) from
      Feedback.Native.raw (padded bound),pad,pairFst_pair]
  have key (x) : Feedback.Native.word (msg x).2=v.names x i :=
    Feedback.Native.raw ((v.core x).typed _ (slot_at v x i).1)
  have exists_pair : ∃ x y, x≠y ∧ msg x=msg y := by
    by_contra! none
    have inject : Function.Injective msg :=
      fun x y eq => Classical.byContradiction fun ne => none x y ne eq
    have size := Fintype.card_le_of_injective _ inject
    change Fintype.card (Choices p I)≤
      Fintype.card ((Fin (stride p) → Bool) × (Fin (Shore.width p) → Bool)) at size
    rw [cardinal,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,Fintype.card_fin,←pow_add] at size
    exact big.not_ge ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size)
  obtain ⟨x,y,ne,same⟩ := exists_pair
  have diff : v.board x≠v.board y := fun eq => ne (v.unique eq)
  have label : v.names x i=v.names y i := by rw [←key x,same,key]
  refine ⟨x,y,diff,label,?_,?_,same_face v h x y i,?_⟩
  · intro eq
    apply diff
    calc
      v.board x=insert (v.names x i) (face v x i) := (Finset.insert_erase (slot_at v x i).1).symm
      _=insert (v.names y i) (face v y i) := by rw [label,eq]
      _=v.board y := Finset.insert_erase (slot_at v y i).1
  · rw [face,face,Finset.card_erase_of_mem (slot_at v x i).1,
      Finset.card_erase_of_mem (slot_at v y i).1,v.size,v.size]
  change out x = out y
  rw [←read x,same,read]

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.same_face
#print axioms CoastlineQ.Own.Cube.OriginCut.sufficient
#print axioms CoastlineQ.Own.Cube.OriginCut.twin
