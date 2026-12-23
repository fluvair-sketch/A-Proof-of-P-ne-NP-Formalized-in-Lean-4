import BoardMatrix

/-! The outer certificate carries the whole panel and a witness for
each diagonal cell. One universally quantified word can test every
off-diagonal entry. Neither k nor a program is existentially guessed. -/
namespace BarrierRoundTrip.Board
open Complexity
open LivePairs (Query yes)
open FixedTests (packed)
open SecondExchange (Square cell)
open scoped Classical
noncomputable section

def language (k : ℕ) : Language :=
  {x | packed (root x) = x ∧ ∃ B : Grid, Square k (root x) B}

theorem packed_iff (k : ℕ) (q : Query) :
    packed q ∈ language k ↔ ∃ B : Grid, Square k q B := by
  simp only [language,Set.mem_ofPred_eq,original, true_and]

def outer : Polynomial ℕ := Polynomial.C (2 * width) * (Polynomial.X + Polynomial.C 2)
def inner : Polynomial ℕ := Polynomial.X + 1

theorem width_eq : width = 72 := by simp [width,Index,I,SecondExchange.Slot]

theorem outer_eq (n : ℕ) : outer.eval n = 144 * (n+2) := by
  simp [outer]

private theorem size {m : ℕ} (a : SecondExchange.Pool m) (n : ℕ)
    (h : ∀ i, (a i).length ≤ n) :
    (SecondExchange.code m a).length ≤ 2*m*(n+1) := by
  induction m with
  | zero => simp [SecondExchange.code]
  | succ m ih =>
    rw [SecondExchange.code,pair_length]
    have b := ih (fun i => a i.succ) (fun i => h i.succ)
    have c := h 0
    rw [Nat.mul_succ 2 m,Nat.add_mul]
    omega

theorem length_bound {k : ℕ} {x : W} {B : Grid} {w : Proofs}
    (sq : Square k (root x) B) (live : diagonal (root x) B w) :
    (encode B w).length ≤ outer.eval x.length := by
  have hi : (root x).1.length ≤ x.length := pairFst_length_le x
  have all (i : Index) : (entries B w i).length ≤ x.length + 1 := by
    rcases i with ⟨i,j⟩|i
    · obtain ⟨n,le,depth⟩ := (sq.1 i).1
      exact (depth j).2.trans_le (le.trans (Nat.succ_le_succ hi))
    · exact (SAT.ThreeSAT.witness_length_le _ _ (live i).1).trans (Nat.succ_le_succ hi)
  have e := size (fun t => entries B w (num.symm t)) (x.length+1) (fun t => all _)
  simp only [outer,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
    Polynomial.eval_X,encode]
  exact e

theorem stack (k : ℕ) :
    language k = polyExistsLang outer (polyForallLang inner (check k)) := by
  ext x
  constructor
  · rintro ⟨canon,B,sq⟩
    have haveW (i : I) : ∃ w, Follow.Ext (cell (root x) B i i) w :=
      ((sq.1 i).2 i).mpr rfl
    choose w live using haveW
    refine ⟨encode B w,length_bound sq live,fun v _ => (check_pair _ _ _ _).mpr ?_⟩
    rw [matrix,(decoded B w).1,(decoded B w).2]
    exact ⟨canon,⟨fun i => (sq.1 i).1,sq.2⟩,live,fun i j =>
      or_iff_not_imp_left.mpr fun ne h => ne (((sq.1 i).2 j).mp ⟨v,h⟩)⟩
  · rintro ⟨z,_,every⟩
    have fields := (check_pair _ _ _ _).mp (every [] (Nat.zero_le _))
    obtain ⟨canon,geom,live,_⟩ := fields
    refine ⟨canon,grid z,fun i => ⟨geom.1 i,fun j => ⟨?_,?_⟩⟩,geom.2⟩
    · rintro ⟨v,hv⟩
      have hi : (root x).1.length ≤ x.length := pairFst_length_le x
      have len : v.length ≤ (root x).1.length+1 :=
        SAT.ThreeSAT.witness_length_le _ _ hv.1
      have bound : v.length ≤ inner.eval (pair x z).length := by
        simp only [inner,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,pair_length]
        omega
      have test := (check_pair _ _ _ _).mp (every v bound)
      exact (test.2.2.2 i j).resolve_right (not_not.mpr hv)
    · intro same
      subst j
      exact ⟨_,live i⟩

theorem in_sigma_two (k : ℕ) : language k ∈ SigmaP 2 := by
  rw [stack]
  exact sigma_two _ _ (check_P k)

theorem decidable_after_return (h : P = NP) (k : ℕ) : language k ∈ P := by
  rw [← collapse_levels h 2]
  exact in_sigma_two k

end
end BarrierRoundTrip.Board

#print axioms BarrierRoundTrip.Board.check_P
#print axioms BarrierRoundTrip.Board.stack
#print axioms BarrierRoundTrip.Board.in_sigma_two
#print axioms BarrierRoundTrip.Board.decidable_after_return
