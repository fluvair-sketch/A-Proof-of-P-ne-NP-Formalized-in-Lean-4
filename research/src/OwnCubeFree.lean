import OwnCubeHull

/-! Equal-length words with arbitrary prescribed coordinates, and three
    ordered bands obtained by fixing the two most significant bits. -/
namespace CoastlineQ.Own.Cube.Free
open KnotRoundTrip.Next.Coast.Native (Bits words words_iff)
open scoped Classical
noncomputable section

theorem fix (s : Bits) (U : Finset ℕ) :
    ∃ W : Finset Bits, W⊆words s.length ∧ 2^(s.length-U.card)≤W.card ∧
      ∀ v∈W, ∀ i∈U, v[i]?=s[i]? := by
  let hit (i : Fin s.length) := i.val∈U
  let locked := Finset.univ.filter hit
  let free := Finset.univ.filter (fun i => ¬hit i)
  have inc : locked.image Fin.val ⊆ U := by
    intro i mem
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    exact (Finset.mem_filter.mp hj).2
  have small := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ Fin.val_injective] at small
  have split : locked.card + free.card = s.length := by
    rw [show locked.card + free.card = (Finset.univ : Finset (Fin s.length)).card from
      Finset.card_filter_add_card_filter_not hit,Finset.card_univ,Fintype.card_fin]
  let put (u : ↥free → Bool) (i : Fin s.length) :=
    if hi : i∈free then u ⟨i,hi⟩ else s.get i
  let build (u : ↥free → Bool) := List.ofFn (put u)
  have inj : Function.Injective build := by
    intro a b eq
    have same : put a = put b := List.ofFn_injective eq
    funext i
    simpa only [put,dite_eq_left i.property] using congrFun same i.val
  refine ⟨Finset.univ.image build,?_,?_,?_⟩
  · intro v mem
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp mem
    exact (words_iff _ _).mpr List.length_ofFn
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro v mem i hi
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp mem
  have size : (build u).length=s.length := List.length_ofFn
  by_cases inside : i<s.length
  · have fixed : (⟨i,inside⟩ : Fin s.length)∉free :=
      fun m => (Finset.mem_filter.mp m).2 hi
    rw [List.getElem?_eq_getElem (inside.trans_eq size.symm),List.getElem?_eq_getElem inside]
    simp only [build,List.getElem_ofFn,put,dite_eq_right fixed,List.get_eq_getElem]
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

private def band (n : ℕ) (a : Bits) := (words (n-2)).image (fun v => v++a)

private theorem size (n : ℕ) (h : 2≤n) (a : Bits) (len : a.length=2) :
    band n a ⊆ words n ∧ (band n a).card=2^(n-2) := by
  constructor
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    rw [words_iff,List.length_append,(words_iff _ _).mp hu,len,Nat.sub_add_cancel h]
  have inj : Function.Injective (fun v : Bits => v++a) := by
    intro u v eq
    exact List.append_cancel_right eq
  rw [band,Finset.card_image_of_injective _ inj,Cylinder.card]

private theorem ordered {n : ℕ} {a b v w : Bits} (lt : Nat.fromBitsLE a < Nat.fromBitsLE b)
    (lo : v∈band n a) (hi : w∈band n b) : Nat.fromBitsLE v < Nat.fromBitsLE w := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp lo
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
  have len := (words_iff _ _).mp hx
  have cap := Nat.fromBitsLE_lt_pow_length x
  rw [len] at cap
  have step := Nat.mul_le_mul_left (2^(n-2)) (show Nat.fromBitsLE a+1≤Nat.fromBitsLE b from lt)
  rw [Nat.mul_succ] at step
  rw [Hull.sum,Hull.sum,len,(words_iff _ _).mp hy]
  omega

/-- Every center in the band with high bits 01 shares the same lower and upper sets. -/
theorem many_middle (n : ℕ) (h : 2≤n) :
    ∃ M L H : Finset Bits, M⊆words n ∧ L⊆words n ∧ H⊆words n ∧
      M.card=2^(n-2) ∧ L.card=2^(n-2) ∧ H.card=2^(n-2) ∧
      ∀ s∈M, (∀ v∈L, Nat.fromBitsLE v < Nat.fromBitsLE s) ∧
        ∀ v∈H, Nat.fromBitsLE s < Nat.fromBitsLE v := by
  obtain ⟨mid,cm⟩ := size n h [true,false] rfl
  obtain ⟨low,cl⟩ := size n h [false,false] rfl
  obtain ⟨high,ch⟩ := size n h [false,true] rfl
  refine ⟨_,_,_,mid,low,high,cm,cl,ch,fun s hs => ⟨fun v hv => ?_,fun v hv => ?_⟩⟩
  · exact ordered (by decide) hv hs
  exact ordered (by decide) hs hv

theorem middle (n : ℕ) (h : 2≤n) :
    ∃ s∈words n, ∃ L H : Finset Bits, L⊆words n ∧ H⊆words n ∧
      2^(n-2)≤L.card ∧ 2^(n-2)≤H.card ∧
      (∀ v∈L, Nat.fromBitsLE v < Nat.fromBitsLE s) ∧
      ∀ v∈H, Nat.fromBitsLE s < Nat.fromBitsLE v := by
  obtain ⟨M,L,H,mid,low,high,cm,cl,ch,each⟩ := many_middle n h
  obtain ⟨s,hs⟩ := Finset.card_pos.mp ((Nat.two_pow_pos _).trans_eq cm.symm)
  exact ⟨s,mid hs,L,H,low,high,cl.ge,ch.ge,each s hs⟩

end
end CoastlineQ.Own.Cube.Free
#print axioms CoastlineQ.Own.Cube.Free.fix
#print axioms CoastlineQ.Own.Cube.Free.many_middle
#print axioms CoastlineQ.Own.Cube.Free.middle
