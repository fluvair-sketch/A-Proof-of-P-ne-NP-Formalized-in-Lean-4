import OwnCubeSignal

/-! One computed failure-row candidate suffices for the explicit
public column. All bit bounds are checked at the actual decoded
code before comparing a physical entry to an existential projection. -/
namespace CoastlineQ.Own.Cube.Public
open Complexity
open KnotRoundTrip.Next Feedback.Native
open Weave.OddCube Weave.Cauchy
open BarrierRoundTrip
open scoped Classical
noncomputable section

abbrev outer (p : W) :=
  ProjectedDensity.Witness (((Polynomial.X : Polynomial ℕ)^3).eval p.length+1)
abbrev inner (q : Polynomial ℕ) (p : W) :=
  ProjectedDensity.Witness (Stack.width (Polynomial.X^3) q p+1)

def chosen (R : W → W) (p c : W) := (defend R p c).take (Shore.width p)
theorem short (R : W → W) (p c : W) : (chosen R p c).length≤Shore.width p :=
  List.length_take_le _ _

/-- An address-by-address version of the existential stack semantics. -/
theorem project_any (d q : Polynomial ℕ) (V : UniformStack.Rules) (p : W)
    (a : ProjectedDensity.Witness (d.eval p.length+1)) :
    ProjectedDensity.project (Stack.explicit d q V p a)=
      UniformStack.cells q V (pair p (Stack.decode a)) := by
  have room : q.eval (pair p (Stack.decode a)).length≤Stack.width d q p :=
    polynomial_eval_mono_nat q (by rw [pair_length];have := Stack.len a;omega)
  funext i j
  rw [ProjectedDensity.project,UniformStack.cells]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨w,hit⟩
    rw [Stack.explicit,decide_eq_true_eq] at hit
    exact ⟨_,hit⟩
  rintro ⟨v,bound,ok⟩
  obtain ⟨w,eq⟩ := Stack.covers v (bound.trans room)
  exact ⟨w,by rw [Stack.explicit,decide_eq_true_eq,eq];exact ⟨bound,ok⟩⟩

theorem project_at (k : Corner) (q : Polynomial ℕ) (p : W) (a : outer p) :
    ProjectedDensity.project (Stack.explicit (Polynomial.X^3) q (rules k) p a)=
      matrix k q p (Stack.decode a) :=
  project_any _ _ _ _ _

variable {q : Polynomial ℕ} {R : W → W}

theorem row_bound (contract : Coast.Contract Shore.dom Shore.body Shore.width q)
    (R : W → W) (p c : W) :
    (chosen R p c).length≤q.eval (pair p c).length :=
  (short _ _ _).trans ((contract.bound _).trans
    (polynomial_eval_mono_nat q (by rw [pair_length];omega)))

/-- At a valid page a genuine failure already has the required
length. At an invalid page every row is outside the body. -/
theorem chosen_bad (contract : Coast.Contract Shore.dom Shore.body Shore.width q)
    (audit : Crossing.contest R) (p c : W) :
    pair (pair p c) (chosen R p c)∉Shore.body ↔ hole p c := by
  constructor
  · rintro miss ⟨valid,all⟩
    apply miss
    by_cases exactWidth : (chosen R p c).length=Shore.width p
    · exact all _ exactWidth
    exact contract.off _ _ _ valid exactWidth
  intro bad
  by_cases valid : p∈Shore.dom
  · have failed := (audit _ valid c).mp (fun all => bad ⟨valid,all⟩)
    have len : (defend R p c).length≤Shore.width p := failed.1.le
    rw [chosen,List.take_of_length_le len]
    exact failed.2
  exact fun accepted => valid (contract.domain _ _ _ accepted)

theorem addresses (contract : Coast.Contract Shore.dom Shore.body Shore.width q)
    (R : W → W) (p c : W) (fee : c.length≤p.length^3) :
    ∃ a : outer p, ∃ w : inner q p, Stack.decode a=c ∧ Stack.decode w=chosen R p c := by
  have cap : c.length≤((Polynomial.X : Polynomial ℕ)^3).eval p.length := by
    simpa only [Polynomial.eval_pow,Polynomial.eval_X] using fee
  have room : (chosen R p c).length≤Stack.width (Polynomial.X^3) q p := by
    apply (row_bound contract R p c).trans
    exact polynomial_eval_mono_nat q (by rw [pair_length];omega)
  obtain ⟨a,ha⟩ := Stack.covers c cap
  obtain ⟨w,hw⟩ := Stack.covers _ room
  exact ⟨a,w,ha,hw⟩

theorem diagonal (k : Corner) (contract : Coast.Contract Shore.dom Shore.body Shore.width q)
    (audit : Crossing.contest R) {p c : W} {a : outer p} {w : inner q p}
    (ha : Stack.decode a=c) (hw : Stack.decode w=chosen R p c) :
    Stack.explicit (Polynomial.X^3) q (rules k) p a k k w=true ↔ hole p c := by
  rw [Stack.explicit,decide_eq_true_eq,UniformStack.bit,ha,hw]
  simp only [rules,ite_true,and_iff_right (row_bound contract R p c),Set.mem_compl_iff]
  exact chosen_bad contract audit p c

/-- The off-diagonal cells are universal and the other diagonal
cells are empty. One bounded w therefore realizes the entire
projection for this address, including the chosen diagonal entry. -/
theorem common_row (k : Corner) (contract : Coast.Contract Shore.dom Shore.body Shore.width q)
    (audit : Crossing.contest R) {p c : W} {a : outer p} {w : inner q p}
    (ha : Stack.decode a=c) (hw : Stack.decode w=chosen R p c) :
    (fun i j => Stack.explicit (Polynomial.X^3) q (rules k) p a i j w)=matrix k q p c := by
  funext i j
  rw [matrix,UniformStack.cells,Stack.explicit,ha,hw]
  apply decide_eq_decide.mpr
  constructor
  · intro selected
    exact ⟨_,selected⟩
  intro found
  refine ⟨row_bound contract R p c,?_⟩
  by_cases equal : i=j
  · subst j
    by_cases atK : i=k
    · subst i
      simp only [rules,ite_true] at found ⊢
      exact (chosen_bad contract audit p c).mpr ((bad contract p c).mp found)
    simp only [rules,ite_true,ite_eq_right atK] at found
    obtain ⟨_,_,none⟩ := found
    exact False.elim none
  simp only [rules,ite_eq_right equal,Set.mem_univ]

theorem column (k : Corner) (contract : Coast.Contract Shore.dom Shore.body Shore.width q)
    (audit : Crossing.contest R) (p c : W) (fee : c.length≤p.length^3) :
    ∃ a : outer p, ∃ w : inner q p,
      Stack.decode a=c ∧ Stack.decode w=chosen R p c ∧
      ProjectedDensity.project (Stack.explicit (Polynomial.X^3) q (rules k) p a)=matrix k q p c ∧
      (Stack.explicit (Polynomial.X^3) q (rules k) p a k k w=true ↔ hole p c) := by
  obtain ⟨a,w,ha,hw⟩ := addresses contract R p c fee
  exact ⟨a,w,ha,hw,by rw [project_at,ha],diagonal k contract audit ha hw⟩

end
end CoastlineQ.Own.Cube.Public
#print axioms CoastlineQ.Own.Cube.Public.project_at
#print axioms CoastlineQ.Own.Cube.Public.chosen_bad
#print axioms CoastlineQ.Own.Cube.Public.common_row
#print axioms CoastlineQ.Own.Cube.Public.column
