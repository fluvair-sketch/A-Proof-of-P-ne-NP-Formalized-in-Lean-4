import KnotBoundary

/-! The error matrix on correct, positive replies has one distinct
last column per nonzero row. In particular its rank is exactly the
number of missed predecessors. No generic-position assumption. -/
namespace KnotRoundTrip.Pivots
open VerifierLift VerifierLift.Known
open Loop (live perm name SlotX)
open Source (Word)
open Complexity BarrierRoundTrip
open scoped Classical
noncomputable section
variable {y a b w : Word} {f : Word → Word}

def missed (f : Word → Word) (y : Word) : Finset Word :=
  (Loop.key y).filter fun t => eligible y t ∧ f (pair y t) ≠ perm y t

theorem mem : a ∈ missed f y ↔ eligible y a ∧ f (pair y a) ≠ perm y a := by
  rw [missed,Finset.mem_filter,Loop.key_mem]
  exact and_iff_right_of_imp (fun h => h.1.1.1)

theorem earlier (ok : correct f) (h : eligible y a) :
    live y (f (pair y a)) ∧ f (pair y a) < a ∧ f (pair y a) ≤ perm y a := by
  have c := (ok y a h).2
  have lt := (c.2.resolve_left h.1.2).2
  exact ⟨c.1,lt,(Loop.predecessor h.1).2 _ c.1.1 lt⟩

theorem at_cell (ok : correct f) (h : eligible y a) (hw : w.length=Shores.span y) :
    restricted f y (name y a) (name y w) =
      if live y w ∧ f (pair y a)<w ∧ w<a then -1 else 0 := by
  obtain ⟨good,lt,_⟩ := earlier ok h
  rw [selected f h w hw]
  have left : Loop.Prow y (f (pair y a)) w ↔ live y w ∧ w≤f (pair y a) :=
    ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,good.1,t.2⟩⟩
  have right : Loop.H y a w ↔ live y w ∧ w<a :=
    ⟨fun t => ⟨t.1,(t.2.resolve_left h.1.2).2⟩,fun t => ⟨t.1,.inr ⟨h.1.1,t.2⟩⟩⟩
  by_cases on' : live y w
  · by_cases below : w ≤ f (pair y a)
    · simp [Loop.indicator,left,right,on',below,not_lt_of_ge below,lt_of_le_of_lt below lt]
    · by_cases hi : w<a <;> simp [Loop.indicator,left,right,on',below,hi,lt_of_not_ge below]
  · simp [Loop.indicator,left,right,on']

theorem diagonal (ok : correct f) (h : a ∈ missed f y) :
    restricted f y (name y a) (name y (perm y a)) = -1 := by
  obtain ⟨el,ne⟩ := mem.mp h
  have e := (perfect y a el).2.1
  rw [at_cell ok el e.1.1,ite_eq_left]
  exact ⟨e,lt_of_le_of_ne (earlier ok el).2.2 ne,(Loop.predecessor el.1).1⟩

theorem above (ok : correct f) (u : eligible y a) (v : eligible y b) (lt : a<b) :
    restricted f y (name y a) (name y (perm y b)) = 0 := by
  have le := (Loop.predecessor v.1).2 _ u.1.1 lt
  rw [at_cell ok u (perfect y b v).2.1.1.1,ite_eq_right]
  exact fun h => not_lt_of_ge le h.2.2

def minor (f : Word → Word) (y : Word) (T : Finset Word) : Orbit.Sq ↥T :=
  (restricted f y).submatrix (fun i => name y i.val) (fun j => name y (perm y j.val))

theorem independent (ok : correct f) {T : Finset Word} (sub : T ⊆ missed f y) :
    (minor f y T).rank=T.card := by
  let M := minor f y T
  have tri : ∀ i j : ↥T, (1+M) i j ≠ 0 → j.val < i.val := by
    intro i j nz
    by_contra no
    apply nz
    rw [Matrix.add_apply,Matrix.one_apply]
    rcases (le_of_not_gt no).eq_or_lt with eq | lt
    · have e : i=j := Subtype.ext eq
      subst j
      rw [ite_eq_left rfl]
      change 1 + restricted f y (name y i.val) (name y (perm y i.val)) = 0
      rw [diagonal ok (sub i.property),add_neg_cancel]
    · rw [ite_eq_right (show i ≠ j from fun e => lt.ne (congrArg Subtype.val e)),zero_add]
      exact above ok (mem.mp (sub i.property)).1 (mem.mp (sub j.property)).1 lt
  have det := Link.unit_down (fun i : ↥T => i.val) (1+M) tri
  rw [show (1 : Orbit.Sq ↥T)-(1+M) = -M by abel, ← Matrix.isUnit_iff_isUnit_det,
    IsUnit.neg_iff] at det
  exact (Matrix.rank_of_isUnit M det).trans (Fintype.card_coe _)

theorem price (ok : correct f) (y : Word) : debt f y=(missed f y).card := by
  apply le_antisymm
  · apply le_trans _ (Finset.card_image_le (s:=missed f y) (f:=name y))
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i off
    funext j
    change restricted f y i j=0
    by_cases h : Loop.inside y i ∧ Loop.inside y j
    · obtain ⟨⟨a,ha,rfl⟩,⟨w,hw,rfl⟩⟩ := h
      by_cases e : eligible y a
      · have same : f (pair y a)=perm y a := by
          by_contra ne
          exact off (Finset.mem_image_of_mem _ (mem.mpr ⟨e,ne⟩))
        rw [selected f e w hw,same,Loop.row,sub_self]
      · have no : ¬keep y (name y a) := by rw [keep,Loop.undo ha];exact e
        simp [restricted,no]
    · simp [restricted,Loop.errors,Loop.square,h]
  · have hit := independent ok (y:=y) (T:=missed f y) (Finset.Subset.refl _)
    exact hit.symm.trans_le (Matrix.rank_submatrix_le _ _ _)

theorem linking (ok : correct f) (y : Word) :
    (Link.pairing (restricted f y)).rank=2*(missed f y).card ∧
    Shear.defectRank (restricted f y)=2*(missed f y).card ∧
    (Shear.YB (restricted f y) ↔ missed f y=∅) := by
  rw [(Link.equal_rank ok _).1,(Link.equal_rank ok _).2,(Link.vanishing ok _).1,
    price ok,Finset.card_eq_zero]
  simp

end
end KnotRoundTrip.Pivots
