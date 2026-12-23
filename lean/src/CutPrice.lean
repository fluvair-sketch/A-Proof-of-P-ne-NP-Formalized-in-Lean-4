import CutClock

/-! The quantitative conversion. The new cost counts only genuine
branching events in physical histories. It is bounded by actual
elapsed steps. An exceptional set estimate holds simultaneously
over ALL allowed positions of the separator. -/
namespace Elevator.Horizontal
open Complexity Finset KnotRoundTrip.Next
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section

variable {n s : ℕ}
theorem number (n : ℕ) : Fintype.card (Data n)=2^n := by simp [Data]
theorem rate {f : Data n → Trace s} (sep : Inside.Coding.independent f) (pos : 0<s)
    {b : ℕ} (bits : s≤2^b) :
    2^n*n ≤ b * ∑ u, useful f (f u) := by
  have h := Inside.Coding.clean_rate (reduced f) (irreducible _ sep) pos (number n)
  have u := h.trans (Nat.pow_le_pow_left bits _)
  rw [number,← pow_mul,← pow_mul,Nat.mul_comm n] at u
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp u

theorem few {f : Data n → Trace s} (sep : Inside.Coding.independent f) (pos : 0<s) (r : ℕ) :
    (univ.filter fun u => useful f (f u)≤r).card ≤ s^r := by
  let U := univ.filter fun u => useful f (f u)≤r
  let g : ↥U → Trace s := fun u => reduced f u.val
  have clean : Inside.Coding.independent g :=
    fun x y h => Subtype.ext (irreducible _ sep _ _ h)
  have bound (u : ↥U) : (g u).length ≤ r := (mem_filter.mp u.property).2
  have k := Inside.Coding.clean_kraft g clean r bound
  have e := sum_le_sum (s:=univ) (f:=fun _ : ↥U => (1:ℕ))
    (g:=fun u => s^(r-(g u).length)) (fun _ _ => Nat.pow_pos pos)
  have c := e.trans k
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one,Fintype.card_coe] using c

variable {P : OneHead} {h : Bits} {t : Data n → ℕ}
def toll (P : OneHead) (h : Bits) (t : Data n → ℕ) (i : Fin (count n)) (u : Data n) :=
  useful (record P h t i) (record P h t i u)
def light (P : OneHead) (h : Bits) (t : Data n → ℕ) (r : ℕ) :=
  univ.filter fun u => ∃ i, toll P h t i u≤r

theorem counted (P : OneHead) (h : Bits) (t : Data n → ℕ) (u : Data n) :
    price P h t u=∑ i,toll P h t i u := rfl

theorem accumulate {r : ℕ} {u : Data n} (big : ∀ i, r≤toll P h t i u) :
    count n*r≤price P h t u := by
  rw [counted]
  have a := sum_le_sum (s:=univ) (f:=fun _ => r) (g:=fun i => toll P h t i u) (fun i _ => big i)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using a

variable (ok : Correct P h t)
include ok

theorem everyone (pos : 0<n) (u : Data n) : count n ≤ price P h t u := by
  letI : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  have one (i) : 1 ≤ toll P h t i u :=
    must_branch _ (independent ok i) u
  simpa only [Nat.mul_one] using accumulate one

theorem mean {b : ℕ} (bits : P.states≤2^b) :
    2^n*(n*count n) ≤ b * ∑ u, price P h t u := by
  have pos : 0<P.states := Fin.pos P.entry
  have q (i) : 2^n*n ≤ b * ∑ u, toll P h t i u :=
    rate (independent ok i) pos bits
  have add := sum_le_sum (s:=univ) (fun i _ => q i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum,sum_comm] at add
  simp_rw [counted]
  rw [← mul_assoc,mul_comm _ (count n)]
  exact add

theorem spread (r : ℕ) :
    (light P h t r).card ≤ count n*P.states^r := by
  let a := fun i => univ.filter fun u => toll P h t i u≤r
  have sub : light P h t r ⊆ univ.biUnion a := by
    intro u hu
    obtain ⟨i,p⟩ := (mem_filter.mp hu).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  apply (card_le_card sub).trans
  apply (card_biUnion_le).trans
  have each (i) : (a i).card ≤ P.states^r :=
    few (independent ok i) (Fin.pos P.entry) r
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => each i)

theorem unavoidable (r : ℕ) :
    ∃ bad : Finset (Data n), bad.card ≤ count n*P.states^r ∧
      ∀ u∉bad, (∀ i, r<toll P h t i u) ∧
        count n*(r+1) ≤ t u ∧
        ∀ j<count n*(r+1), ∃! q, barrier P h t j u q := by
  refine ⟨_,spread ok r,fun u hu => ?_⟩
  have a (i) : r < toll P h t i u :=
    lt_of_not_ge (fun p => hu (mem_filter.mpr ⟨mem_univ _,i,p⟩))
  have bound : count n*(r+1) ≤ price P h t u := accumulate a
  exact ⟨a,bound.trans (bounded _ _ _ _),fun _ lo => hit _ _ _ _ (lo.trans_le bound)⟩

end
end Elevator.Horizontal
#print axioms Elevator.Horizontal.everyone
#print axioms Elevator.Horizontal.mean
#print axioms Elevator.Horizontal.spread
#print axioms Elevator.Horizontal.unavoidable
