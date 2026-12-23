import FWQuantJoint
import Mathlib.Data.Fintype.Powerset

/-! A Boolean-vector form of Pajor's counting argument. The project
    build does not include Mathlib.Combinatorics.SetFamily.Shatter.
    We split on a varying coordinate without deleting it from the
    ambient type, then count small coordinate sets by padded lists. -/
namespace FinalWeave.WeftShatter
open scoped Classical
noncomputable section
variable {n M : ℕ}

def free (S : Finset (Fin n → Bool)) (D : Finset (Fin n)) :=
  ∀ x : Fin n → Bool, ∃ y ∈ S, ∀ i ∈ D, y i = x i

def family (S : Finset (Fin n → Bool)) := Finset.univ.filter (free S)

theorem mem {S : Finset (Fin n → Bool)} {D : Finset (Fin n)} :
    D ∈ family S ↔ free S D := by simp [family]

theorem monotone {S T : Finset (Fin n → Bool)} (h : S ⊆ T) :
    family S ⊆ family T := by
  intro D hd
  apply mem.mpr
  intro x
  obtain ⟨y,hy,e⟩ := mem.mp hd x
  exact ⟨y,h hy,e⟩

private theorem avoid {S : Finset (Fin n → Bool)} {D : Finset (Fin n)}
    {i : Fin n} {b : Bool} (fixed : ∀ y ∈ S, y i=b) (hd : D ∈ family S) : i ∉ D := by
  intro hi
  obtain ⟨y,hy,e⟩ := mem.mp hd (fun _ => !b)
  have no : b = !b := (fixed y hy).symm.trans (e i hi)
  cases b <;> contradiction

theorem pajor (S : Finset (Fin n → Bool)) : S.card ≤ (family S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases split : ∃ x ∈ S, ∃ y ∈ S, ∃ i, x i ≠ y i
    · obtain ⟨x,hx,y,hy,i,ne⟩ := split
      let A := S.filter (fun v => v i = x i)
      let B := S.filter (fun v => v i ≠ x i)
      have sa : A ⊆ S := Finset.filter_subset _ _
      have sb : B ⊆ S := Finset.filter_subset _ _
      have lowA : A ⊂ S := ⟨sa,fun h => ne (Finset.mem_filter.mp (h hy)).2.symm⟩
      have lowB : B ⊂ S := ⟨sb,fun h => (Finset.mem_filter.mp (h hx)).2 rfl⟩
      have atA (v) (h : v∈A) : v i=x i := (Finset.mem_filter.mp h).2
      have atB (v) (h : v∈B) : v i=(!x i) := by
        exact (by decide : ∀ v w : Bool, v≠w → v=(!w)) _ _ (Finset.mem_filter.mp h).2
      let U := family A ∪ family B
      let V := family A ∩ family B
      have offU (D) (hd : D∈U) : i∉D :=
        (Finset.mem_union.mp hd).elim (avoid atA) (avoid atB)
      have offV (D) (hd : D∈V) : i∉D := avoid atA (Finset.mem_inter.mp hd).1
      have both : U ⊆ family S := Finset.union_subset (monotone sa) (monotone sb)
      have lift : V.image (insert i) ⊆ family S := by
        intro D hd
        obtain ⟨d,m,rfl⟩ := Finset.mem_image.mp hd
        apply mem.mpr
        intro z
        by_cases e : z i=x i
        · obtain ⟨v,hv,r⟩ := mem.mp (Finset.mem_inter.mp m).1 z
          refine ⟨v,sa hv,fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl|k
          · exact (atA _ hv).trans e.symm
          exact r j k
        obtain ⟨v,hv,r⟩ := mem.mp (Finset.mem_inter.mp m).2 z
        refine ⟨v,sb hv,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|k
        · exact (atB _ hv).trans ((by decide : ∀ v w : Bool, v≠w → v=(!w)) _ _ e).symm
        exact r j k
      have apart : Disjoint U (V.image (insert i)) := by
        refine Finset.disjoint_left.mpr fun D hd m => ?_
        obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp m
        exact offU _ hd (Finset.mem_insert_self ..)
      have inj : Set.InjOn (insert i) (↑V : Set (Finset (Fin n))) := by
        intro a ha b hb eq
        have h := congrArg (fun v : Finset (Fin n) => v.erase i) eq
        simpa only [Finset.erase_insert (offV a ha), Finset.erase_insert (offV b hb)] using h
      have bound := Finset.card_le_card (Finset.union_subset both lift)
      rw [Finset.card_union_of_disjoint apart,Finset.card_image_iff.mpr inj] at bound
      have pay : A.card+B.card=S.card := Finset.card_filter_add_card_filter_not _
      exact pay.symm.trans_le ((Nat.add_le_add (ih _ lowA) (ih _ lowB)).trans
        ((Finset.card_union_add_card_inter (family A) (family B)).symm.trans_le bound))
    push Not at split
    have small : S.card ≤ 1 :=
      Finset.card_le_one.mpr (fun x a y b => funext (split x a y b))
    by_cases h : S.Nonempty
    · obtain ⟨y,hy⟩ := h
      exact small.trans (Finset.card_pos.mpr ⟨∅,mem.mpr
        (fun _ => ⟨y,hy,fun i hi => (Finset.notMem_empty i hi).elim⟩)⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
    exact Nat.zero_le _

private def pad (M : ℕ) (D : Finset (Fin n)) (i : Fin M) : Option (Fin n) :=
  if h : i.val < D.card then some (D.equivFin.symm ⟨i.val,h⟩).val else none

private theorem appears (D : Finset (Fin n)) (room : D.card≤M) (a : Fin n) :
    a ∈ D ↔ ∃ i : Fin M, pad M D i=some a := by
  constructor
  · intro h
    let j := D.equivFin ⟨a,h⟩
    refine ⟨Fin.castLE room j,?_⟩
    change (if h : j.val<D.card then some (D.equivFin.symm ⟨j.val,h⟩).val else none)=_
    rw [dite_eq_left j.isLt]
    exact congrArg (fun v : D => some v.val) (D.equivFin.symm_apply_apply ⟨a,h⟩)
  rintro ⟨i,h⟩
  unfold pad at h
  split at h
  · rename_i e
    exact Option.some.inj h ▸ (D.equivFin.symm ⟨i.val,e⟩).property
  contradiction

theorem rich (S : Finset (Fin n → Bool)) (big : (n+1)^M < S.card) :
    ∃ (site : Fin M ↪ Fin n) (pack : (Fin M → Bool) → (Fin n → Bool)),
      (∀ x, pack x∈S) ∧ (∀ x i, pack x (site i)=x i) := by
  have find : ∃ D ∈ family S, M ≤ D.card := by
    by_contra! small
    have inj : Set.InjOn (pad M) (↑(family S) : Set (Finset (Fin n))) := by
      intro A m B h eq
      ext i
      rw [appears A (small A m).le,appears B (small B h).le,eq]
    have limit := Finset.card_le_univ ((family S).image (pad M))
    rw [Finset.card_image_iff.mpr inj,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_option,Fintype.card_fin] at limit
    exact big.not_ge ((pajor S).trans limit)
  obtain ⟨D,m,h⟩ := find
  let site : Fin M ↪ Fin n :=
    ⟨fun i => (D.equivFin.symm (Fin.castLE h i)).val,by
      intro i j e
      have q : Fin.castLE h i=Fin.castLE h j := D.equivFin.symm.injective (Subtype.ext e)
      exact Fin.ext (congrArg (@Fin.val D.card) q)⟩
  have lift (x : Fin M → Bool) : ∃ y ∈ S, ∀ i, y (site i)=x i := by
    obtain ⟨y,hy,e⟩ := mem.mp m (Function.extend site x (fun _ => false))
    exact ⟨y,hy,fun i => (e _ (D.equivFin.symm (Fin.castLE h i)).property).trans
      (site.injective.extend_apply x _ i)⟩
  choose pack hp ok using lift
  exact ⟨site,pack,hp,ok⟩

end
end FinalWeave.WeftShatter
#print axioms FinalWeave.WeftShatter.pajor
#print axioms FinalWeave.WeftShatter.rich
