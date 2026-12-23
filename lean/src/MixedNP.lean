import MixedData
import BoardEnd

/-!
One accepting extension and one full-length rejected extension suffice
whenever the mixed-root construction works beyond a fixed cutoff.
The cutoff can be nonuniform, but is fixed before any input is given.
-/
namespace BarrierRoundTrip.Mixed
open Complexity LivePairs FixedTests
open SecondExchange (Square Panel)
open BarrierRoundTrip.Board (root language)
open scoped Classical
noncomputable section

/-- In one row the diagonal prefix extends to a witness. A different
slot is dead, so padding that slot to full length yields a nonwitness. -/
theorem need {k : ℕ} {q : LivePairs.Query} {A : SecondExchange.Panel 7}
    (sq : SecondExchange.Square k q A) : mixed q := by
  obtain ⟨⟨n,cap,below⟩,sole⟩ := sq.1 none
  obtain ⟨w,ok,pre⟩ := (sole none).mpr rfl
  have positive : yes q := ⟨w,ok,(below none).1.trans pre⟩
  let u := A none (some 0)
  have dead : ¬yes (q.1,u) := mt (sole (some 0)).mp (by decide)
  have len : u.length = n := (below (some 0)).2
  let tail := List.replicate (q.1.length+1 - n) false
  have origin : q.2 <+: u := (below (some 0)).1
  refine ⟨positive,u++tail,?_,origin.trans (List.prefix_append u tail),?_⟩
  · rw [List.length_append,len,show tail.length = q.1.length+1 - n from List.length_replicate]
    omega
  · exact fun h => dead ⟨_,h,List.prefix_append u tail⟩

def evidence (q : Query) (w b : W) : Prop :=
  Follow.Ext q w ∧ b.length = q.1.length + 1 ∧ q.2 <+: b ∧ ¬Follow.Ext q b

theorem mixed_iff (q : Query) : mixed q ↔ ∃ w b, evidence q w b := by
  constructor
  · rintro ⟨⟨w,hw⟩,b,len,pre,no⟩
    exact ⟨w,b,hw,len,pre,fun ok => no ok.1⟩
  · rintro ⟨w,b,hw,len,pre,no⟩
    exact ⟨⟨w,hw⟩,b,len,pre,fun ok => no ⟨ok,pre⟩⟩

def bound : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 5

theorem cert_size {x w b : W} (h : evidence (root x) w b) :
    (pair w b).length ≤ bound.eval x.length := by
  have a := SAT.ThreeSAT.witness_length_le _ _ h.1.1
  have z := h.2.1
  have r : (root x).1.length ≤ x.length := pairFst_length_le x
  rw [pair_length,bound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- The last disjunction only consults a fixed finite table. A long
noncanonical input cannot pass the first condition. On a canonical short
input the evidence bounds the root prefix, so take returns the entire x. -/
def accepts (k N : ℕ) (x z : W) :=
  packed (root x) = x ∧ evidence (root x) (pairFst z) (pairSnd z) ∧
    (N ≤ (root x).1.length ∨ x.take (3*N+3) ∈ language k)

def verifier (k N : ℕ) : Language :=
  {t | accepts k N (pairFst t) (pairSnd t)}

theorem verifier_pair (k N : ℕ) (x z : W) :
    pair x z ∈ verifier k N ↔ accepts k N x z := by
  simp only [verifier,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

theorem verifier_P (k N : ℕ) : verifier k N ∈ P := by
  have x := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have p := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have w := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have b := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have cap := (UnaryFn.length x).add (UnaryFn.const 1)
  have bl := UnaryFn.length b
  have len : FPPred (fun t => (pairSnd (pairSnd t)).length =
      (pairFst (pairFst t)).length + 1) :=
    ((FPPred.le bl cap).and (FPPred.le cap bl)).of_iff fun _ => le_antisymm_iff.symm
  have canon := Board.eq_fp (mem_FP_pair x p) pairFst_mem_FP
  have checks := (Board.ext_fp x p w).and
    (len.and ((Board.prefix_fp p b).and (Board.ext_fp x p b).not))
  have large := FPPred.le (UnaryFn.const N) (UnaryFn.length x)
  have short := FPPred.of_bounded_key
    (take_mem_FP pairFst_mem_FP (UnaryFn.const (3*N+3)))
    (L:=3*N+3) (fun _ => List.length_take_le _ _) (fun v => v ∈ language k)
  exact FPPred.mem_P (canon.and (checks.and (large.or short)))

private theorem full_key {x w b : W} {N : ℕ} (canon : packed (root x) = x)
    (h : evidence (root x) w b) (small : (root x).1.length < N) :
    x.take (3*N+3) = x := by
  have limit := h.2.2.1.length_le.trans_eq h.2.1
  have len : x.length = 2*(root x).1.length + 2 + (root x).2.length :=
    (congrArg List.length canon.symm).trans (pair_length _ _)
  exact List.take_of_length_le (by omega)

theorem one_block {k N : ℕ}
    (big : ∀ q : Query, N ≤ q.1.length → mixed q → ∃ A : Panel 7, Square k q A) :
    language k = polyExistsLang bound (verifier k N) := by
  ext x
  constructor
  · intro hit
    obtain ⟨canon,A,sq⟩ := hit
    obtain ⟨w,b,h⟩ := (mixed_iff _).mp (need sq)
    refine ⟨pair w b,cert_size h,(verifier_pair _ _ _ _).mpr ?_⟩
    rw [accepts,pairFst_pair,pairSnd_pair]
    refine ⟨canon,h,?_⟩
    by_cases le : N ≤ (root x).1.length
    · exact Or.inl le
    · right
      rw [full_key canon h (Nat.lt_of_not_ge le)]
      exact ⟨canon,A,sq⟩
  · rintro ⟨z,_,ok⟩
    obtain ⟨canon,h,test⟩ := (verifier_pair _ _ _ _).mp ok
    by_cases le : N ≤ (root x).1.length
    · exact ⟨canon,big _ le ((mixed_iff _).mpr ⟨_,_,h⟩)⟩
    · have mem := test.resolve_left le
      rw [full_key canon h (Nat.lt_of_not_ge le)] at mem
      exact mem

theorem np_of_threshold {k N : ℕ}
    (big : ∀ q : Query, N ≤ q.1.length → mixed q → ∃ A : Panel 7, Square k q A) :
    language k ∈ NP := by
  rw [one_block big]
  exact BarrierRoundTrip.exists_bound bound (verifier_P k N)

theorem np_of_large
    (big : ∀ q : LivePairs.Query, 16384 ≤ q.1.length → mixed q →
      ∃ A : SecondExchange.Panel 7, SecondExchange.Square 2 q A) :
    BarrierRoundTrip.Board.language 2 ∈ Complexity.NP :=
  np_of_threshold big

end
end BarrierRoundTrip.Mixed

#print axioms BarrierRoundTrip.Mixed.need
#print axioms BarrierRoundTrip.Mixed.verifier_P
#print axioms BarrierRoundTrip.Mixed.one_block
#print axioms BarrierRoundTrip.Mixed.np_of_large
