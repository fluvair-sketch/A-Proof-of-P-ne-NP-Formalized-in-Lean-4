import NMany
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Every one of a small collection of arbitrary column sets which
contains v must contain many *genuinely lower* alternatives for one
and the same plan. The sets may overlap and need not be efficiently
computable. The chosen block is allowed to differ across sets. -/
namespace KnotRoundTrip.Next.Fan
open Finset
open scoped Classical
noncomputable section

variable {t : ℕ} {J : Type} [Fintype J]

def choicesAt (s : Finset (Row t)) (v : Row t) (i : Fin (4*t)) :=
  rich (sectionAt s v i) (v i) (8*t) (2^t)

def avoids (s : Finset (Row t)) (v : Row t) : Finset (Plan t) :=
  if v∈s then Fintype.piFinset (fun i => univ \ choicesAt s v i) else ∅

theorem avoided (s : Finset (Row t)) (v : Row t) (a : v∈s)
    (e : ∀ i, 2*t≤(choicesAt s v i).card) :
    (avoids s v).card*2^t≤Fintype.card (Plan t) := by
  have small (i) : (univ \ choicesAt s v i).card ≤ 6*t := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := e i;omega
  rw [avoids,ite_eq_left a,Fintype.card_piFinset]
  have p : (∏ i, (univ \ choicesAt s v i).card)≤(6*t)^(4*t) := by
    refine le_trans (prod_le_prod' (g:=fun _ => 6*t) (fun i _ => small i)) ?_
    simp
  have compare : (6*t)^4 * 2 ≤ (8*t)^4 := by
    rw [mul_pow,mul_pow,mul_right_comm]
    exact Nat.mul_le_mul_right _ (by decide)
  apply (Nat.mul_le_mul_right (2^t) p).trans
  have size : Fintype.card (Plan t)=(8*t)^(4*t) := by simp [Plan]
  rw [size,pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left compare t

theorem select (pos : 0<t) (sets : J → Finset (Row t))
    (space : Fintype.card J * (4*t)<2^t) :
    ∃ (v : Row t) (p : Plan t), ∀ j, v∈sets j → ∃ i, p i∈choicesAt (sets j) v i := by
  obtain ⟨v,r⟩ := find_row sets space
  have rare (j : J) : (avoids (sets j) v).card*2^t≤Fintype.card (Plan t) := by
    by_cases h : v∈sets j
    · exact avoided _ _ h (r j h)
    simp [avoids,h]
  haveI : Nonempty (Plan t) := ⟨fun _ => ⟨0,by omega⟩⟩
  have less : Fintype.card J<2^t :=
    (Nat.le_mul_of_pos_right _ (by omega : 0<4*t)).trans_lt space
  obtain ⟨p,h⟩ := outside (fun j => avoids (sets j) v) rare less
  refine ⟨v,p,fun j m => ?_⟩
  by_contra! none
  apply h j
  rw [avoids,ite_eq_left m,Fintype.mem_piFinset]
  exact fun i => mem_sdiff.mpr ⟨mem_univ _,none i⟩

def near (v : Row t) (p : Plan t) (x : Row t) :=
  ∃ i w, x=Function.update v i w ∧ dropAt (v i) w (p i).val

theorem not_self (v : Row t) (p : Plan t) : ¬near v p v := by
  rintro ⟨i,w,e,h⟩
  exact drop_ne h (by simpa using (congrFun e i).symm)

theorem spread (pos : 0<t) (sets : J → Finset (Row t))
    (space : Fintype.card J * (4*t)<2^t) :
    ∃ (v : Row t) (p : Plan t), ∀ j, v∈sets j →
      2^t ≤ ((sets j).filter (near v p)).card := by
  obtain ⟨v,p,h⟩ := select pos sets space
  refine ⟨v,p,fun j s => ?_⟩
  obtain ⟨i,w⟩ := h j s
  let A := lower (sectionAt (sets j) v i) (v i) (p i).val
  have l : 2^t≤A.card := (mem_filter.mp w).2
  have f : Function.Injective (Function.update v i) := by
    intro a b e;simpa using congrFun e i
  have sub : A.image (Function.update v i) ⊆ (sets j).filter (near v p) := by
    intro a m
    obtain ⟨w,y,rfl⟩ := mem_image.mp m
    obtain ⟨q,u⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨(mem_filter.mp q).2,i,w,rfl,u⟩
  exact l.trans ((card_image_of_injective A f).symm.le.trans (card_le_card sub))

end
end KnotRoundTrip.Next.Fan
