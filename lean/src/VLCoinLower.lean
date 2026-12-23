import VLQueries

/-! A finite uniform seed set, with worst-case cost measured over all
seeds. A lower bound is needed even on the zero-mark oracle. Arbitrary
adaptive runs are permitted. The seed count need not be a power of two. -/
namespace VerifierLift.Query
noncomputable section
open scoped Classical
open Complexity
open Source (Word)
open Known (ID)
variable {x : Word} {m t q : ℕ}
variable {C : Type} [Fintype C]

def wrong (P : C → Probe) (t : ℕ) (x : Word) (D : Finset (ID m)) :=
  Finset.univ.filter (fun c => ¬((P c).votes (oracle x D) ↔
    Fault.High t (oracle x D) (input x m)))

def reliable (P : C → Probe) (t : ℕ) (x : Word) (m : ℕ) :=
  ∀ D : Finset (ID m), 3*(wrong P t x D).card ≤ Fintype.card C

def lows (P : C → Probe) (x : Word) (m : ℕ) :=
  Finset.univ.filter (fun c => ¬(P c).votes (base x m))

theorem low_count {P : C → Probe} (ht : 2≤t) (h : reliable P t x m) :
    2*Fintype.card C ≤ 3*(lows P x m).card := by
  have e : wrong P t x (∅ : Finset (ID m))=(lows P x m)ᶜ := by
    ext c
    have no : ¬Fault.High t (base x m) (input x m) :=
      fun v => Finset.not_nonempty_empty ((amplified ht x (∅ : Finset (ID m))).mp v)
    constructor
    · intro err
      apply Finset.mem_compl.mpr
      intro low
      exact (Finset.mem_filter.mp err).2 (iff_of_false (Finset.mem_filter.mp low).2 no)
    · intro out
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun iff' =>
        Finset.mem_compl.mp out (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,fun vote => no (iff'.mp vote)⟩)⟩
  have l := h ∅
  rw [e] at l
  have size := Finset.card_compl_add_card (lows P x m)
  omega

theorem necessary {P : C → Probe} (ht : 2≤t) (h : reliable P t x m) (i : ID m) :
    (lows P x m).card ≤
      2*((lows P x m).filter (fun c => i ∈ touched x m (P c))).card := by
  let good := (lows P x m).filter (fun c => i ∈ touched x m (P c))
  have cover : lows P x m ⊆ good ∪ wrong P t x {i} := by
    intro c mem
    by_cases hit : (P c).votes (oracle x {i})
    · have no := (Finset.mem_filter.mp mem).2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,required _ _ _ no hit⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun yes => ?_⟩)
      exact hit (yes.mpr ((amplified ht x {i}).mpr (Finset.singleton_nonempty _)))
  have l := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have e := low_count ht h
  have u := h {i}
  change (lows P x m).card ≤ 2*good.card
  omega

theorem double_count {P : C → Probe} (ht : 2≤t) (h : reliable P t x m) :
    2^m*(lows P x m).card ≤
    2*∑ c ∈ lows P x m, ((P c).asks (base x m)).card := by
  let L := lows P x m
  have d : (∑ i : ID m, (L.filter (fun c => i∈touched x m (P c))).card) =
      ∑ c ∈ L, (touched x m (P c)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    simp
  have g := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => necessary ht h (i : ID m))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum,d] at g
  exact g.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun c _ => fewer x m (P c))))

theorem mean_lower {P : C → Probe} (ht : 2≤t) (h : reliable P t x m) :
    2^m*Fintype.card C ≤ 3*∑ c, ((P c).asks (base x m)).card := by
  have a := Nat.mul_le_mul_left (2^m) (low_count ht h)
  rw [mul_left_comm,mul_left_comm (2^m) 3] at a
  have b := double_count ht h
  have d : (∑ c ∈ lows P x m, ((P c).asks (base x m)).card) ≤
      ∑ c, ((P c).asks (base x m)).card :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

theorem worst_lower [Nonempty C] {P : C → Probe} (ht : 2≤t) (h : reliable P t x m)
    (cap : ∀ c, ((P c).asks (base x m)).card ≤ q) : 2^m ≤ 2*q := by
  have a := low_count ht h
  have pos : 0<(lows P x m).card := by
    have b : 0<Fintype.card C := Fintype.card_pos
    omega
  have b := Finset.sum_le_sum (s:=lows P x m) (fun c _ => cap c)
  rw [Finset.sum_const,smul_eq_mul] at b
  have d := (double_count ht h).trans (Nat.mul_le_mul_left 2 b)
  rw [mul_comm (lows P x m).card q,← mul_assoc] at d
  exact Nat.le_of_mul_le_mul_right d pos

end
end VerifierLift.Query
