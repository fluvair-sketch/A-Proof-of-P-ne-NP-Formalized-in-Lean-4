import SuffixScan
import LevelTwo

/-! Necessary depth of every high-level collision.
The exponent counts available coordinates, including potentially unused
variable indices. Neither the number of satisfying assignments nor a
lower bound against arbitrary decision algorithms is asserted. -/
namespace BarrierRoundTrip.Suffix
open Complexity Complexity.SAT LivePairs FixedTests SecondExchange
open scoped Classical
noncomputable section

private theorem truncate {φ : CNF} {p t : W}
    (hit : ThreeSAT.Witness φ.encode (p++t)) :
    ThreeSAT.Witness φ.encode (p ++ t.take (φ.maxVar+1-p.length)) := by
  obtain ⟨⟨ψ,eq,cap,ev⟩,syntaxOk⟩ := hit
  have same := CNF.encode_injective eq
  subst ψ
  let r := φ.maxVar+1-p.length
  refine ⟨⟨φ,rfl,?_,?_⟩,syntaxOk⟩
  · rw [List.length_append] at cap
    rw [List.length_append,List.length_take];omega
  · have cut := CNF.eval_take (p++t) φ (p.length+r) (by unfold r;omega)
    rw [List.take_length_add_append] at cut
    exact cut.trans ev

/-- A high square has no readily verified prefixes. This uses just
the first candidate, whose unused suffix consists entirely of zeros. -/
theorem no_certificate : ∃ K : ℕ, ∀ k ≥ K, ∀ (q : Query) (A : Panel 7),
    Square k q A → ∀ i j, ¬ThreeSAT.Witness q.1 (A i j) := by
  obtain ⟨K,work⟩ := lower 0
  refine ⟨K,fun k ge q A sq i j hit => ?_⟩
  have bad := work k ge q A sq i j [] (by rw [List.append_nil];exact hit)
  rw [pow_zero] at bad
  exact Nat.not_succ_le_zero 0 bad

/-- All address-appended panels use the diagonal itself as a witness.
They cannot persist through all levels, even if the address length is
allowed to grow and the formula is chosen anew for each level. -/
theorem static_cutoff : ∃ K : ℕ, ∀ k ≥ K, ∀ q a,
    Static.positive q a → ¬ Square k q (Static.main a) := by
  obtain ⟨K,stop⟩ := no_certificate
  refine ⟨K,fun k ge q a diag sq => ?_⟩
  have check := (diag none).1
  apply stop k ge q _ sq none none
  change ThreeSAT.Witness q.1
    (PanelFormula.candidate (Weave.OddCube.add (e.symm none) (e.symm none)) ++ a)
  rw [(by decide : ∀ i : Weave.OddCube.Corner, Weave.OddCube.add i i = Weave.OddCube.origin)
    (e.symm none)]
  exact check

/-- At every fixed power, beyond a sufficiently fine level, the
unassigned tail up to the last variable has more bit strings than that
power of the input length. All slots of a row have the same length. -/
theorem depth (c : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∀ (φ : CNF) (p : W) (A : Panel 7),
    Square k (φ.encode,p) A → ∀ i j,
      (φ.encode.length+2)^c < 2^(φ.maxVar+1-(A i j).length) := by
  obtain ⟨K,work⟩ := lower c
  refine ⟨K,fun k ge φ p A sq i j => ?_⟩
  obtain ⟨w,hw,t,ht⟩ := ((sq.1 i).2 i).mpr rfl
  have full : ThreeSAT.Witness φ.encode (A i i ++ t) := ht ▸ hw
  let r := φ.maxVar+1-(A i i).length
  have small : ThreeSAT.Witness φ.encode (A i i ++ t.take r) := truncate full
  have too := work k ge (φ.encode,p) A sq i i (t.take r) small
  have strict := lt_of_le_of_lt too (Nat.fromBitsLE_lt_pow_length (t.take r))
  obtain ⟨n,_,h⟩ := (sq.1 i).1
  have same := (h i).2.trans (h j).2.symm
  rw [← same]
  exact lt_of_lt_of_le strict (Nat.pow_le_pow_right (by decide)
    (show (t.take r).length ≤ r from List.length_take_le _ _))

theorem before_core (c : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∀ (q : Query) (A : Panel 7),
    Square k q A → ∀ i j, (q.1.length+2)^c < 2^(Mixed.core q - (A i j).length) := by
  obtain ⟨K,ok⟩ := depth c
  refine ⟨K,fun k ge q A sq i j => ?_⟩
  obtain ⟨_,⟨⟨φ,code,_,_⟩,_⟩,_⟩ := ((sq.1 i).2 i).mpr rfl
  have raw : q.1 = φ.encode := code
  obtain ⟨x,p⟩ := q
  dsimp only at raw
  subst x
  have le : φ.maxVar+1 ≤ Mixed.core (φ.encode,p) := by
    have := Mixed.variable_bound φ
    change φ.maxVar+1 ≤ φ.encode.length/2+1
    omega
  exact lt_of_lt_of_le (ok k ge φ p A sq i j)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right le _))

end
end BarrierRoundTrip.Suffix
#print axioms BarrierRoundTrip.Suffix.no_certificate
#print axioms BarrierRoundTrip.Suffix.static_cutoff
#print axioms BarrierRoundTrip.Suffix.depth
#print axioms BarrierRoundTrip.Suffix.before_core
