import NWeight

/-! Lift a bound on one fiber to the full product. No column
symmetry is assumed, even when all coordinates except one are fixed. -/
namespace KnotRoundTrip.Next.Fan
open Finset
open scoped Classical
noncomputable section

abbrev Row (t : ℕ) := Fin (4*t) → Block (width t)
abbrev Plan (t : ℕ) := Fin (4*t) → Fin (8*t)
variable {t : ℕ}

section Union
variable {X J : Type} [Fintype X] [Fintype J]

theorem aggregated (F : J → Finset X) (r : ℕ)
    (h : ∀ j, (F j).card*r≤Fintype.card X) :
    (univ.biUnion F).card * r ≤ Fintype.card J * Fintype.card X := by
  calc
    _ ≤ (∑ j, (F j).card)*r := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ j, (F j).card*r := sum_mul ..
    _ ≤ ∑ _j : J, Fintype.card X := sum_le_sum (fun j _ => h j)
    _ = _ := by simp

theorem outside [Nonempty X] (F : J → Finset X) {r : ℕ}
    (h : ∀ j, (F j).card*r≤Fintype.card X) (space : Fintype.card J<r) :
    ∃ x, ∀ j, x∉F j := by
  by_contra! all
  have c : univ.biUnion F=univ := by
    ext x
    obtain ⟨j,v⟩ := all x
    exact iff_of_true (mem_biUnion.mpr ⟨j,mem_univ _,v⟩) (mem_univ _)
  have u := aggregated F r h
  rw [c,card_univ,mul_comm] at u
  exact (not_lt_of_ge u) (Nat.mul_lt_mul_of_pos_right space Fintype.card_pos)

end Union

def sectionAt (s : Finset (Row t)) (v : Row t) (i : Fin (4*t)) :=
  univ.filter (fun w => Function.update v i w∈s)

def thin (s : Finset (Row t)) (i : Fin (4*t)) :=
  univ.filter fun v => v i∈bad (sectionAt s v i) (8*t) (2^t) (2*t)

theorem put_mem (s : Finset (Row t)) (v : Row t) (i : Fin (4*t)) :
    v i∈sectionAt s v i ↔ v∈s := by simp [sectionAt]

theorem thin_iff (s : Finset (Row t)) (i : Fin (4*t)) (v : Row t) :
    v∈thin s i ↔ v∈s ∧ (rich (sectionAt s v i) (v i) (8*t) (2^t)).card<2*t := by
  simp only [thin,mem_filter,mem_univ,true_and,bad,put_mem]

theorem thin_update (s : Finset (Row t)) (i : Fin (4*t)) (v : Row t) (w : Block (width t)) :
    Function.update v i w∈thin s i ↔ w∈bad (sectionAt s v i) (8*t) (2^t) (2*t) := by
  have e : sectionAt s (Function.update v i w) i=sectionAt s v i := by
    ext a;simp [sectionAt]
  simp [thin,e]

/-- Bijection (v,w) ↦ (v[i:=w],vᵢ), which is its own inverse. -/
theorem sparse (s : Finset (Row t)) (i : Fin (4*t)) :
    (thin s i).card * 2^t ≤ Fintype.card (Row t) := by
  let A := thin s i ×ˢ (univ : Finset (Block (width t)))
  let B := (univ : Finset (Row t × Block (width t))).filter
    (fun p => Function.update p.1 i p.2∈thin s i)
  let flip : Row t × Block (width t) → Row t × Block (width t) :=
    fun p => (Function.update p.1 i p.2,p.1 i)
  have e : A.card=B.card := by
    apply card_bij' (fun p _ => flip p) (fun p _ => flip p)
    · rintro ⟨v,w⟩ m
      simp [A] at m
      simp [flip,B,m]
    · rintro ⟨v,w⟩ m
      simp [B] at m
      simp [flip,A,m]
    all_goals rintro ⟨v,w⟩ _;simp [flip]
  have m : B.card=∑ v : Row t, (bad (sectionAt s v i) (8*t) (2^t) (2*t)).card := by
    simp only [B,card_filter,Fintype.sum_prod_type,thin_update]
    refine sum_congr rfl (fun v _ => ?_)
    rw [← card_filter]
    simp
  have g : B.card * 2^t ≤ Fintype.card (Row t) * Fintype.card (Block (width t)) := by
    rw [m,sum_mul]
    exact (sum_le_sum (s:=univ) (fun v _ => one t (sectionAt s v i))).trans_eq (by simp)
  rw [← e,show A.card=(thin s i).card * Fintype.card (Block (width t)) by
    rw [show A=thin s i ×ˢ (univ : Finset (Block (width t))) by rfl,card_product,card_univ],
    mul_right_comm] at g
  exact Nat.le_of_mul_le_mul_right g Fintype.card_pos

theorem find_row {J : Type} [Fintype J] (sets : J → Finset (Row t))
    (space : Fintype.card J * (4*t)<2^t) :
    ∃ v : Row t, ∀ j, v∈sets j → ∀ i, 2*t≤
      (rich (sectionAt (sets j) v i) (v i) (8*t) (2^t)).card := by
  obtain ⟨v,p⟩ := outside (fun p : J × Fin (4*t) => thin (sets p.1) p.2)
    (r:=2^t) (fun _ => sparse _ _) (by rwa [Fintype.card_prod,Fintype.card_fin])
  exact ⟨v,fun j h i => le_of_not_gt fun a => p (j,i) ((thin_iff _ _ _).mpr ⟨h,a⟩)⟩

end
end KnotRoundTrip.Next.Fan
