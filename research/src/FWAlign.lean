import FWLastCapacity

/-! Compare the one-bit families in chapter 16 with the last-row
    population. Keep the original N^3 price and the same page. -/
namespace FinalWeave.Alignment
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Port
open CoastlineQ.Own.Cube.Bundle (Trail)
open CoastlineQ.Own.Cube.OriginCut (Pairs)
open PNP.Replay (Slot)
open PNP.Weaving (Supply)
open _root_.Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {p : Bits} {E u h b r n d K J t : ℕ}

theorem board_bound (B : Board E) : 2^E ≤ B.page.length^3 := by
  have inside (i : Slot E) : B.site i < B.page.length^3 :=
    (List.getElem?_eq_some_iff.mp (B.single i).2.1).choose.trans_le (B.short i)
  let f : Slot E → Fin (B.page.length^3) := fun i => ⟨B.site i,inside i⟩
  have inj : Function.Injective f := fun i j eq => B.sites (congrArg Fin.val eq)
  simpa [Slot] using Fintype.card_le_of_injective f inj

/-- Even with arbitrary re-encoding at the same price, every copy
    of a chapter-16 board occupies a distinct physical bit per slot. -/
theorem no_square (size : p.length=J*2^u) (large : J^3 < 2^(3*u)) :
    ¬∃ B : Board (2*(3*u)), B.page=p := by
  rintro ⟨B,same⟩
  have cap := board_bound B
  rw [same,size,Nat.mul_pow,←pow_mul,show u*3=3*u by omega,
    show 2*(3*u)=3*u+3*u by omega,pow_add] at cap
  exact (Nat.mul_lt_mul_of_pos_right large (Nat.two_pow_pos (3*u))).not_ge cap

/-- A cover by d boards need not have equal block sizes or disjoint
    images. Assign each candidate to just one witnessing board. -/
def cover (p : Bits) (n d : ℕ) :=
  ∃ (dim : Fin d → ℕ) (B : ∀ k, Board (dim k)),
    (∀ k, (B k).page=p) ∧
    Nonempty (Fin n ↪ (Σ k : Fin d, Slot (dim k)))

theorem cover_bound (h : cover p n d) : n≤d*p.length^3 := by
  obtain ⟨dim,B,same,⟨f⟩⟩ := h
  have a := Fintype.card_le_of_injective _ f.injective
  rw [Fintype.card_fin,Fintype.card_sigma] at a
  calc
    n ≤ ∑ k : Fin d, Fintype.card (Slot (dim k)) := a
    _ ≤ ∑ _k : Fin d, p.length^3 := by
      apply Finset.sum_le_sum
      intro k _
      simpa [Slot,same k] using board_bound (B k)
    _ = _ := by simp

theorem block_count (large : p.length^6 < K*n) (blocks : cover p n d) :
    p.length^3 < K*d := by
  by_contra! le
  apply large.not_ge
  calc
    K*n ≤ K*(d*p.length^3) := Nat.mul_le_mul_left _ (cover_bound blocks)
    _ = K*d*p.length^3 := (Nat.mul_assoc ..).symm
    _ ≤ p.length^3*p.length^3 := Nat.mul_le_mul_right _ le
    _ = p.length^6 := by ring

/-- Count the whole answer transcript on a full board. h context
    responses alone omit the (r+1) residual alternatives. -/
theorem context_only (eq : n=2^h*(r+1)) (positive : 0<r) :
    2^h<n := by
  rw [eq]
  exact lt_mul_of_one_lt_right (Nat.two_pow_pos _) (by omega)

theorem transcript (eq : n=2^h*(r+1)) (power : r+1=2^b) :
    n=2^(h+b) := by rw [eq,power,pow_add]

/-- Grant the suggested identifications h=b, r+1=K as numerical
    hypotheses. They rule out a tag-only decoder, not a dialogue. -/
theorem forced_miss (big : (2^E)^2<K*n)
    (eq : 2^(2*E)=2^h*(r+1)) (same : r+1=K) : 2^h<n := by
  by_contra! le
  apply big.not_ge
  rw [←pow_mul,show E*2=2*E by omega,eq,same,Nat.mul_comm (2^h)]
  exact Nat.mul_le_mul_left _ le

/-- No *fixed* number of original boards covers the actual archive
    throughout the cofinal scales of the last-row construction. -/
theorem cofinal (s : Supply) :
    ∃ K : ℕ, 0<K ∧ ∀ L d : ℕ,
      ∃ (p : Bits) (t u n : ℕ) (F H R : Bits → Bits) (T : Finset Bits)
        (P : Pairs p n) (f : Slot (3*u) → Pairs.Input n) (e : Corner ↪ Slot (3*u)),
        L≤u ∧ Trail.Final F H p (t+1) T ∧
        (2^(3*u))^2 ≤ p.length^6 ∧ p.length^6<K*(t+1) ∧
        ¬cover p (t+1) d ∧
        (∀ b, LastStep.locator s P f e F H R T t b ↔ t+1≤2^b) := by
  obtain ⟨K,pos,old⟩ := LastStep.quadratic s
  refine ⟨K,pos,fun L d => ?_⟩
  obtain ⟨p,t,u,n,F,H,R,T,P,f,e,high,_,run,power,count,rule⟩ := old (max L (K*d))
  obtain ⟨le,nd⟩ := max_le_iff.mp high
  refine ⟨p,t,u,n,F,H,R,T,P,f,e,le,run,power,count,?_,fun b => (rule b).1⟩
  intro cov
  have less := block_count count cov
  have small : p.length^3 < 2^(3*u) :=
    less.trans (nd.trans_lt (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : u≤3*u))))
  have fail := Nat.pow_lt_pow_left small (by decide : 2≠0)
  rw [←pow_mul] at fail
  exact fail.not_ge power

end
end FinalWeave.Alignment
#print axioms FinalWeave.Alignment.board_bound
#print axioms FinalWeave.Alignment.no_square
#print axioms FinalWeave.Alignment.cover_bound
#print axioms FinalWeave.Alignment.block_count
#print axioms FinalWeave.Alignment.context_only
#print axioms FinalWeave.Alignment.transcript
#print axioms FinalWeave.Alignment.forced_miss
#print axioms FinalWeave.Alignment.cofinal
