import OwnCubeCellAt

/-! Two uniform computations precede the explicit diagonal read.
The candidate is fixed before the row finder is chosen. Neither
program depends on a polynomial certificate for the row width or
on a selected corner. -/
namespace CoastlineQ.Own.Cube.Public
open Complexity Complexity.Cobham
open PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next Feedback.Native
open Weave.OddCube Weave.Cauchy
open BarrierRoundTrip
open scoped Classical
noncomputable section

theorem selector (collapse : Complexity.P=Complexity.NP) :
    ∃ F∈FP, ∀ p, (F p).length≤p.length^3 ∧
      (p∈Shore.Q ↔ Coast.Eligible Shore.dom Shore.body Shore.width p (F p)) := by
  obtain ⟨f,fp,works⟩ := (Shore.solutions collapse).1
  let F := fun p : W => (f p).take (p.length^3)
  have paid : F∈FP := take_mem_FP fp ((UnaryFn.length id_mem_FP).pow_const 3)
  refine ⟨F,paid,fun p => ⟨List.length_take_le _ _,?_,?_⟩⟩
  · intro yes
    have h := (works p).mp yes
    have same : F p=f p := List.take_of_length_le h.2.1
    exact same.symm ▸ h
  rintro ⟨dom,fee,test⟩
  exact (Shore.original p).mpr ⟨dom,F p,fee,test⟩

def selected (R F : W → W) (p : W) := chosen R p (F p)

theorem selected_fp {R F : W → W} (hr : R∈FP) (hf : F∈FP) : selected R F∈FP :=
  take_mem_FP (mem_FP_comp (mem_FP_pair id_mem_FP hf) hr) (uniformCompactRowLength_unary 2)

theorem selected_width (R F : W → W) (p : W) :
    (selected R F p).length≤Shore.width p := short _ _ _

theorem read_cell {q : Polynomial ℕ} {R F : W → W} (k : Corner)
    (contract : Coast.Contract Shore.dom Shore.body Shore.width q)
    (audit : Crossing.contest R) (p : W)
    (fee : (F p).length≤p.length^3)
    (right : p∈Shore.Q ↔ Coast.Eligible Shore.dom Shore.body Shore.width p (F p))
    {a : outer p} {w : inner q p} (ha : Stack.decode a=F p) (hw : Stack.decode w=selected R F p) :
    Stack.explicit (Polynomial.X^3) q (rules k) p a k k w=false ↔ p∈Shore.Q := by
  rw [Bool.eq_false_iff,ne_eq,diagonal k contract audit ha hw,hole,not_not,right]
  exact ⟨fun h => ⟨h.1,fee,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

/-- One choice of outer address for the page, and one row address
at each allowed width, work simultaneously for every corner. -/
theorem same_addresses {R F : W → W}
    (valid : ∀ p, (F p).length≤p.length^3 ∧
      (p∈Shore.Q ↔ Coast.Eligible Shore.dom Shore.body Shore.width p (F p)))
    (audit : Crossing.contest R) (p : W) :
    ∃ a : outer p, Stack.decode a=F p ∧
      ∀ q : Polynomial ℕ, Coast.Contract Shore.dom Shore.body Shore.width q →
        ∃ w : inner q p, Stack.decode w=selected R F p ∧
          ∀ k : Corner,
          ProjectedDensity.project (Stack.explicit (Polynomial.X^3) q (rules k) p a)=matrix k q p (F p) ∧
          (fun i j => Stack.explicit (Polynomial.X^3) q (rules k) p a i j w)=matrix k q p (F p) ∧
          (Stack.explicit (Polynomial.X^3) q (rules k) p a k k w=false ↔ p∈Shore.Q) := by
  obtain ⟨fee,ok⟩ := valid p
  have cap : (F p).length≤((Polynomial.X : Polynomial ℕ)^3).eval p.length := by
    simpa only [Polynomial.eval_pow,Polynomial.eval_X] using fee
  obtain ⟨a,ha⟩ := Stack.covers _ cap
  refine ⟨a,ha,fun q contract => ?_⟩
  obtain ⟨_,w,_,hw⟩ := addresses contract R p (F p) fee
  exact ⟨w,hw,fun k => ⟨by rw [project_at,ha],common_row k contract audit ha hw,
    read_cell k contract audit p fee ok ha hw⟩⟩

theorem locator (collapse : Complexity.P=Complexity.NP) :
    ∃ F∈FP,
      (∀ p, (F p).length≤p.length^3 ∧
        (p∈Shore.Q ↔ Coast.Eligible Shore.dom Shore.body Shore.width p (F p))) ∧
      ∀ R∈FP, Crossing.contest R → ∃ G∈FP,
        (∀ p, G p=(defend R p (F p)).take (Shore.width p) ∧ (G p).length≤Shore.width p) ∧
        ∀ q : Polynomial ℕ, Coast.Contract Shore.dom Shore.body Shore.width q →
        ∀ (k : Corner) (p : W), ∃ a : outer p, ∃ w : inner q p,
          Stack.decode a=F p ∧ Stack.decode w=G p ∧
          ProjectedDensity.project (Stack.explicit (Polynomial.X^3) q (rules k) p a)=matrix k q p (F p) ∧
          (Stack.explicit (Polynomial.X^3) q (rules k) p a k k w=false ↔ p∈Shore.Q) := by
  obtain ⟨F,hf,valid⟩ := selector collapse
  refine ⟨F,hf,valid,fun R hr audit => ⟨selected R F,selected_fp hr hf,
    fun p => ⟨rfl,selected_width _ _ _⟩,fun q contract k p => ?_⟩⟩
  obtain ⟨a,ha,rows⟩ := same_addresses valid audit p
  obtain ⟨w,hw,values⟩ := rows q contract
  exact ⟨a,w,ha,hw,(values k).1,(values k).2.2⟩

end
end CoastlineQ.Own.Cube.Public
#print axioms CoastlineQ.Own.Cube.Public.selector
#print axioms CoastlineQ.Own.Cube.Public.selected_fp
#print axioms CoastlineQ.Own.Cube.Public.same_addresses
#print axioms CoastlineQ.Own.Cube.Public.locator
