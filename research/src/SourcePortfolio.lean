import SourceWitness

/-! Strong quantifier order. Find one source x BEFORE any choice
of r polynomial-range indices is made. Then every such selection
leaves a pair of forced, opposite prefixes with the same r answers.
The selection may depend arbitrarily on x. -/
namespace KnotRoundTrip.Next.Feasible.Source
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Reserve (node width guess)
open Spot.Ordered (obstruction)
open scoped Classical
noncomputable section

def limit (q : Polynomial ℕ) (x : W) := q.eval (width x)
def Good (r : ℕ) (q : Polynomial ℕ) (x : W) (I : Fin r → ℕ) :=
  ∀ i, I i<limit q x
def equal (D : Language) {r : ℕ} (I : Fin r → ℕ) (x p t : W) :=
  ∀ i, (Complexity.pair (node x p) (guess (I i))∈D ↔
         Complexity.pair (node x t) (guess (I i))∈D)
def clash (D : Language) {r : ℕ} (I : Fin r → ℕ) (x : W) :=
  ∃ p t, forced x p ∧ forced x t ∧ asks x p ∧ ¬asks x t ∧ equal D I x p t
def resists (D : Language) (q : Polynomial ℕ) (r : ℕ) (x : W) :=
  ∀ I : Fin r → ℕ, Good r q x I → clash D I x

theorem single (sep : P≠NP) {D : Language} (d : D∈P) (q : Polynomial ℕ) (r m : ℕ) :
    ∃ x∈ThreeSAT.language, m≤x.length ∧ resists D q r x := by
  by_contra no
  have chooseI (x : W) : ∃ I : Fin r → ℕ,
      (∀ i, I i≤limit q x) ∧ (x∈ThreeSAT.language → m≤x.length → ¬clash D I x) := by
    by_cases h : x∈ThreeSAT.language ∧ m≤x.length
    · have t : ¬resists D q r x := fun u => no ⟨x,h.1,h.2,u⟩
      unfold resists at t
      push Not at t
      obtain ⟨I,g,u⟩ := t
      exact ⟨I,fun i => (g i).le,fun _ _ => u⟩
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,fun a b => (h ⟨a,b⟩).elim⟩
  choose f v h using chooseI
  let T := fun i : Fin r => {t : Query |
    Complexity.pair (node t.1 t.2) (guess (f t.1 i))∈D}
  have observed (i) : T i∈watches := by
    refine ⟨D,d,q+1,fun x => ⟨f x i,?_,fun _ _ => Iff.rfl⟩⟩
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact Nat.lt_succ_of_le (v x i)
  let record := fun i => (⟨T i,observed i⟩ : ↥watches)
  let B := univ.image record
  obtain ⟨x,yes,len,p,t,l,u,a,b,agree⟩ := joint sep B m
  exact h x yes len ⟨p,t,l,u,a,b,fun i =>
    agree (record i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩

def all := ∀ D∈P, ∀ q : Polynomial ℕ, ∀ r m : ℕ,
    ∃ x∈ThreeSAT.language, m≤x.length ∧ resists D q r x

theorem condition : (all ↔ P≠NP) ∧ (all ↔ PNP.ArithmeticTransfer.SourceTransfer) := by
  have t : all ↔ P≠NP := by
    refine ⟨fun h e => ?_,fun s _ d => single s d⟩
    let D := pairFst ⁻¹' obstruction
    have d : D∈P := mem_P_preimage pairFst_mem_FP
      (e.symm ▸ Spot.Ordered.complete_problem.2.1.1)
    obtain ⟨x,_,_,f⟩ := h D d 1 1 0
    obtain ⟨p,t,_,_,a,b,c⟩ := f (fun _ => 0) (by intro i;simp [limit])
    have j := c 0
    simp only [D,Set.mem_preimage,pairFst_pair] at j
    exact b (j.mp a)
  exact ⟨t,t.trans Positive.Lap.r1_strength.symm⟩
end
end KnotRoundTrip.Next.Feasible.Source
