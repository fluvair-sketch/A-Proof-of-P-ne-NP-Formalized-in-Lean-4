import ImageSection

/-!
# Reverse weaving on the selected records

Start with all full witnesses. When folding depth i+1 onto i, erase a right
record exactly when its left sibling has an extension. This is a predicate
on the completed witness, with no address supplied to a machine. -/
namespace SolverImage
open PNP.PrefixLanguage (Word Live)
open PNP.Transfer (Reader Correct)
open Complexity.SAT.ThreeSAT (Witness witness_length_le)

def Ousted (x w : Word) (i : ℕ) : Prop :=
  ∃ p : Word, p.length = i ∧ p ++ [true] <+: w ∧ Live x (p ++ [false])

theorem Back.full {x w p : Word} (h : Back x w p) : Witness x w ∧ w.length = x.length+1 := by
  induction h with
  | stop hw h0 h1 => exact ⟨hw,(no_children_iff hw).mp ⟨h0,h1⟩⟩
  | zero _ ih => exact ih
  | one _ _ ih => exact ih

theorem common_prefix {p q w : Word} (hp : p <+: w) (hq : q <+: w) (len : p.length = q.length) :
    p = q := by
  have h := List.prefix_iff_eq_take.mp hp
  rw [len] at h
  exact h.trans (List.prefix_iff_eq_take.mp hq).symm

private theorem snoc {q : Word} {i : ℕ} (len : q.length = i+1) :
    ∃ (p : Word) (b : Bool), p.length = i ∧ q = p ++ [b] := by
  induction q using List.reverseRecOn with
  | nil => simp at len
  | append_singleton p b _ => exact ⟨p,b,by simpa using len,rfl⟩

private theorem same_child {p q w : Word} {a b : Bool} (hp : p ++ [a] <+: w)
    (hq : q ++ [b] <+: w) (h : p.length = q.length) : p = q ∧ a = b := by
  have e := common_prefix hp hq (by simp [h])
  have ep := common_prefix ((List.prefix_append p [a]).trans hp)
    ((List.prefix_append q [b]).trans hq) h
  subst q
  exact ⟨rfl,by simpa using e⟩

/-- At the top layer the selected image is exactly the set of full witnesses. -/
theorem top (x w : Word) : w ∈ image x (x.length+1) ↔ Witness x w ∧ w.length = x.length+1 := by
  constructor
  · rintro ⟨p,_,h⟩; exact h.full
  · rintro ⟨hw,h⟩
    obtain ⟨a,b⟩ := (no_children_iff hw).mpr h
    exact ⟨w,h,.stop hw a b⟩

/-- Exact one-step elimination. A legal but unselected answer is not a
counterexample to a statement about the image. -/
theorem fold (x w : Word) (i : ℕ) (room : i < x.length+1) :
    w ∈ image x i ↔ w ∈ image x (i+1) ∧ ¬ Ousted x w i := by
  constructor
  · rintro ⟨p,len,h⟩
    cases h with
    | stop hw h0 h1 =>
      have he := (no_children_iff hw).mp ⟨h0,h1⟩
      omega
    | zero tail =>
      refine ⟨⟨_,by simp [len],tail⟩,?_⟩
      rintro ⟨q,hq,hpre,_⟩
      exact Bool.false_ne_true (same_child tail.prefix_of hpre (len.trans hq.symm)).2
    | one tail dead =>
      refine ⟨⟨_,by simp [len],tail⟩,?_⟩
      rintro ⟨q,hq,hpre,live⟩
      have ep := (same_child tail.prefix_of hpre (len.trans hq.symm)).1
      exact dead (ep.symm ▸ live)
  · rintro ⟨⟨q,len,h⟩,safe⟩
    obtain ⟨p,b,hp,rfl⟩ := snoc len
    refine ⟨p,hp,?_⟩
    cases b with
    | false => exact .zero h
    | true => exact .one h (fun live => safe ⟨p,hp,h.prefix_of,live⟩)

/-- Unroll the image test backwards. Surviving depths form a final segment. -/
theorem exact_image (x w : Word) (d : ℕ) (hd : d ≤ x.length+1) :
    w ∈ image x d ↔ Witness x w ∧ w.length = x.length + 1 ∧
    ∀ i, d ≤ i → i < x.length + 1 → ¬ Ousted x w i := by
  generalize eq : x.length + 1 - d = t
  induction t generalizing d with
  | zero =>
    have h : d = x.length + 1 := by omega
    rw [h,top]
    exact ⟨fun a => ⟨a.1,a.2,fun _ le lt => False.elim (Nat.not_le_of_lt lt le)⟩,
        fun a => ⟨a.1,a.2.1⟩⟩
  | succ t ih =>
    have room : d < x.length+1 := by omega
    rw [fold x w d room,ih (d+1) room (by omega)]
    constructor
    · rintro ⟨⟨hw,hl,h⟩,safe⟩
      refine ⟨hw,hl,?_⟩
      intro i le lt
      by_cases e : d=i
      · exact e ▸ safe
      · exact h i (by omega) lt
    · rintro ⟨hw,hl,h⟩
      exact ⟨⟨hw,hl,fun i le lt => h i (by omega) lt⟩,h d le_rfl room⟩

theorem nested {x : Word} {d e : ℕ} (h : d ≤ e) (he : e ≤ x.length+1) : image x d ⊆ image x e := by
  intro w hw
  obtain ⟨a,b,c⟩ := (exact_image x w d (h.trans he)).mp hw
  exact (exact_image x w e he).mpr ⟨a,b,fun i hi => c i (h.trans hi)⟩

theorem last_blocker {x w : Word} (ok : Witness x w) (full : w.length = x.length + 1)
    (i : ℕ) (hi : i < x.length + 1) (hit : Ousted x w i)
    (last : ∀ j, i < j → j < x.length + 1 → ¬ Ousted x w j) :
    ∀ d ≤ x.length+1, w ∈ image x d ↔ i < d := by
  intro d hd
  rw [exact_image x w d hd]
  exact ⟨fun h => lt_of_not_ge fun le => h.2.2 i le hi hit,
    fun le => ⟨ok,full,fun j hj => last j (lt_of_lt_of_le le hj)⟩⟩
end SolverImage
