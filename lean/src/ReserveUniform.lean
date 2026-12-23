import ReserveSelection

/-! Class with logarithmic-length selection. A test is one ordinary
P predicate with a single index below a fixed polynomial bound.
The index may be an arbitrary function of the exact length alone.
This class includes every unary length lookup. -/
namespace KnotRoundTrip.Next.Feasible.Reserve
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.Observation (HasCommonBoundary BooleanClosed)
open Spot.Ordered (obstruction)
open scoped Classical
noncomputable section

def tests : Set Language :=
  {L | ∃ D∈P, ∃ q : Polynomial ℕ, ∀ n, ∃ i<q.eval n, ∀ x : W,
    x.length=n → (pair x (guess i)∈D ↔ x∈L)}

theorem included : P ⊆ tests := by
  intro L h
  refine ⟨_,mem_P_preimage pairFst_mem_FP h,1,fun n => ⟨0,by simp,?_⟩⟩
  intro x _
  rw [Set.mem_preimage,pairFst_pair]

theorem lengths (S : Set ℕ) : {x : W | x.length∈S}∈tests := by
  let D : Language := {v | (pairSnd v).length=1}
  have p : D∈P := FPPred.mem_P (FPPred.eq (UnaryFn.length pairSnd_mem_FP) (UnaryFn.const 1))
  refine ⟨D,p,Polynomial.C 2,fun n => ?_⟩
  by_cases t : n∈S
  · exact ⟨1,by simp,fun x e => by simp [D,guess,e,t]⟩
  exact ⟨0,by simp,fun x e => by simp [D,guess,e,t]⟩

theorem polynomial_bound (p : Polynomial ℕ) :
    UnaryFn (fun z => p.eval (pairFst z).length) :=
  (UnaryFn.length (polyRulerFn_mem_FP p pairFst_mem_FP)).of_eq (fun _ => polyRuler_length _ _)

def firstArg (p : Polynomial ℕ) (z : W) :=
  pair (pairFst z) (guess ((pairSnd z).length % p.eval (pairFst z).length))
def secondArg (p : Polynomial ℕ) (z : W) :=
  pair (pairFst z) (guess ((pairSnd z).length / p.eval (pairFst z).length))

theorem pair_test {D E : Language} (d : D∈P) (e : E∈P) (p : Polynomial ℕ) :
    firstArg p ⁻¹' D ∩ secondArg p ⁻¹' E ∈P := by
  have f : firstArg p ∈ FP :=
    mem_FP_pair pairFst_mem_FP (UnaryFn.index.mod (polynomial_bound p)).mem_FP
  have g : secondArg p ∈ FP :=
    mem_FP_pair pairFst_mem_FP (UnaryFn.index.div (polynomial_bound p)).mem_FP
  exact P_inter (mem_P_preimage f d) (mem_P_preimage g e)

theorem product {D E q r : ℕ} (a : D<q) (b : E<r) :
    D+q*E<q*r ∧ (D+q*E)%q=D ∧ (D+q*E)/q=E := by
  have u := Nat.mul_le_mul_left q (show E+1≤r from b)
  rw [Nat.mul_succ] at u
  refine ⟨by omega,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a],?_⟩
  rw [Nat.add_mul_div_left _ _ (by omega : 0<q),Nat.div_eq_of_lt a,zero_add]

theorem closed : BooleanClosed tests := by
  constructor
  · exact included empty_mem_P
  · rintro A ⟨D,d,p,h⟩
    refine ⟨Dᶜ,P_compl d,p,fun n => ?_⟩
    obtain ⟨i,u,t⟩ := h n
    exact ⟨i,u,fun x a => not_congr (t x a)⟩
  rintro A B ⟨D,d,p,h⟩ ⟨E,e,r,t⟩
  refine ⟨_,pair_test d e p,p*r,fun n => ?_⟩
  obtain ⟨i,a,c⟩ := h n
  obtain ⟨j,b,f⟩ := t n
  obtain ⟨low,one,two⟩ := product a b
  refine ⟨_,by rw [Polynomial.eval_mul];exact low,fun x l => ?_⟩
  simp only [Set.mem_inter_iff,Set.mem_preimage,firstArg,secondArg,pairFst_pair,pairSnd_pair,
    guess,List.length_replicate,l,one,two]
  exact and_congr (c _ l) (f _ l)

theorem verdict : (obstruction∈tests ↔ P=NP) ∧
    (HasCommonBoundary tests obstruction ↔ PNP.ArithmeticTransfer.SourceTransfer) := by
  have eq : obstruction∈tests ↔ P=NP := by
    constructor
    · rintro ⟨D,p,q,h⟩
      apply iff_collapse.2.1.mp
      refine ⟨D,p,q,fun n => ?_⟩
      obtain ⟨i,u,t⟩ := h n
      exact ⟨i,u,fun x l _ => t x l⟩
    intro e
    exact included (e.symm ▸ Spot.Ordered.complete_problem.2.1.1)
  rw [PNP.Observation.hasCommonBoundary_iff_notMem closed]
  exact ⟨eq,(not_congr eq).trans Positive.Lap.r1_strength.symm⟩

end
end KnotRoundTrip.Next.Feasible.Reserve
