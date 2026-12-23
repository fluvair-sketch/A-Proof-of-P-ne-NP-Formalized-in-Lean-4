import OwnLate

/-! A finite potential argument. A menu is fixed before the
challenger. On the corresponding nonempty uniform set every
further legal menu keeps a calculable fraction simultaneously.
The adversary and the family of possible menus may be infinite. -/
namespace CoastlineQ.Own.Distribution
open scoped Classical
noncomputable section

variable {X Y : Type} (U : Finset X) (good : Y → Prop)
    (cost : Y → ℕ) (hit : Y → X → Prop)

def bill (s : Finset Y) := ∑ i∈s, cost i
def valid (s : Finset Y) := ∀ i∈s, good i
def keep (u : Finset X) (s : Finset Y) := u.filter fun x => ∀ i∈s, hit i x

theorem member {s : Finset Y} {x : X} :
    x∈keep hit U s ↔ x∈U ∧ ∀ i∈s, hit i x := Finset.mem_filter

theorem intersection (s t : Finset Y) :
    keep hit U (s∪t)=keep hit (keep hit U s) t := by
  ext x
  simp only [member,Finset.forall_mem_union,and_assoc]

theorem subadditive (s t : Finset Y) :
    bill cost (s∪t)≤bill cost s+bill cost t :=
  (Nat.le_add_right _ (bill cost (s∩t))).trans_eq Finset.sum_union_inter

def protects (cap : ℕ) :=
  ∀ s : Finset Y, valid good s → bill cost s≤cap → (keep hit U s).Nonempty

def potential (h b : ℕ) (s : Finset Y) :=
  (keep hit U s).card^b * 2^(h*bill cost s)

structure Stable (h b : ℕ) (s : Finset Y) : Prop where
  admissible : valid good s
  charge : bill cost s≤b
  inhabited : (keep hit U s).Nonempty
  bound : ∀ t : Finset Y, valid good t → bill cost t≤b →
    (keep hit U s).card^b ≤ (keep hit (keep hit U s) t).card^b * 2^(h*bill cost t)

variable {U good cost hit} {h b : ℕ}

theorem choose (positive : 0<h) (size : U.card≤2^h) (room : protects U good cost hit (b+b)) :
    ∃ s, Stable U good cost hit h b s := by
  let Test (n : ℕ) := ∃ s : Finset Y, valid good s ∧ bill cost s≤b+b ∧ potential U cost hit h b s=n
  have empty : Test (potential U cost hit h b ∅) := ⟨∅,by simp [valid],by simp [bill],rfl⟩
  have yes : ∃ n, Test n := ⟨_,empty⟩
  obtain ⟨s,g,v,e⟩ := Nat.find_spec yes
  have min (t : Finset Y) (a : valid good t) (c : bill cost t≤b+b) :
      potential U cost hit h b s≤potential U cost hit h b t :=
    e.trans_le (Nat.find_min' yes ⟨t,a,c,rfl⟩)
  have pos := Finset.card_pos.mpr (room s g v)
  have small : bill cost s≤b := by
    have l := Nat.find_min' yes empty
    rw [←e] at l
    have zero : keep hit U ∅=U := by ext; simp [member]
    have p : potential U cost hit h b ∅=U.card^b := by
      simp only [potential,zero,bill,Finset.sum_empty,Nat.mul_zero,pow_zero,mul_one]
    rw [p] at l
    have w : 2^(h*bill cost s)≤2^(h*b) := by
      rw [pow_mul 2 h b]
      exact (Nat.le_mul_of_pos_left _ (pow_pos pos _)).trans (l.trans (Nat.pow_le_pow_left size _))
    exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp w) positive
  refine ⟨s,g,small,room s g v,fun t a c => ?_⟩
  have add := subadditive cost s t
  have low := min (s∪t) (by rw [valid,Finset.forall_mem_union];exact ⟨g,a⟩) (by omega)
  unfold potential at low
  rw [intersection] at low
  apply Nat.le_of_mul_le_mul_right _ (by exact Nat.two_pow_pos (h*bill cost s))
  apply low.trans
  rw [Nat.mul_assoc,←pow_add,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_left _ (add.trans_eq (Nat.add_comm ..))

end
end CoastlineQ.Own.Distribution
#print axioms CoastlineQ.Own.Distribution.choose
