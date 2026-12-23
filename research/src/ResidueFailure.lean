import ResiduePredict

/-! Finite strong lower bound for one entire length. With all other
data fixed, at most a 2^(-n-3) fraction of free rectangles have
even one advised strategy accurate on seven eighths of the rows.
No independence between strategies is used. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

open BoxParity (covered)
variable {n : ℕ}
def easy (U B : BooleanOracle) (n : ℕ) :=
  (univ : Finset (Data n)).filter fun y => ¬hard n (family U (vary B n) y)

theorem rare (U B : BooleanOracle) (h : ripe n) :
    2^(n+3)*(easy U B n).card≤Fintype.card (Data n) := by
  obtain ⟨E,e,v⟩ := uniform U B h
  let G := covered E (reads U B n) (options n) (2*quota n)
  have a := size_info h
  have j : n+4≤quota n := a.2.2.2.2.1
  have r : R n=16*quota n := a.2.2.2.2.2.1
  have q : 3^quota n*G.card≤2^(R n*S n) :=
    BoxParity.many (fun c _ i => v c i) (cap n) r (sufficient h)
  have k : 2^(n+4)≤3^quota n :=
    (Nat.pow_le_pow_right (by decide : 0<2) j).trans (Nat.pow_le_pow_left (by decide) _)
  have g := (Nat.mul_le_mul_right _ k).trans q
  have z : easy U B n⊆E∪G := by
    intro y t
    by_cases s : y∈E
    · exact mem_union_left _ s
    apply mem_union_right
    have b : ¬hard n (family U (vary B n) y) := (mem_filter.mp t).2
    unfold hard at b
    push Not at b
    obtain ⟨c,m,f⟩ := b
    rw [mistake] at f
    exact mem_biUnion.mpr ⟨(c,BoxParity.wrong (reads U B n c) y),
      mem_product.mpr ⟨m,mem_filter.mpr ⟨mem_univ _,by change (BoxParity.wrong (reads U B n c) y).card≤2*quota n;omega⟩⟩,
      mem_filter.mpr ⟨mem_univ _,s,rfl⟩⟩
  have w : Fintype.card (Data n)=2^(R n*S n) := by simp [Data,BoxParity.Point,BitString]
  rw [w]
  have y := (Nat.mul_le_mul_left (2^(n+3)) ((card_le_card z).trans (card_union_le _ _)))
  rw [mul_add] at y
  rw [pow_succ 2 (n+3),mul_right_comm] at e g
  omega

end
end KnotRoundTrip.Next.Residue
