import PaperOrder

/-! Under the collapse hypothesis, canonicalize by a bounded search
for a representative with no shorter or lexicographically earlier
equivalent public word. All comparisons are internal to the first
stage. The sole transmitted object is the resulting representative. -/
namespace Elevator.Paper.Representative
open Complexity BarrierRoundTrip
open scoped Classical
noncomputable section
variable {E : Bits → Bits → Prop}

def Fast (E : Bits → Bits → Prop) :=
  ∀ {f g : Bits → Bits}, f∈FP → g∈FP → FPPred (fun z => E (f z) (g z))

def graph (E : Bits → Bits → Prop) : Language :=
  {z | Least E (pairFst z) (pairSnd z)}

theorem universal {B : Language} (eq : P=NP) (h : B∈P) :
    FPPred (fun z => ∀ w : Bits, w.length≤z.length → pair z w∈B) := by
  have bad : polyExistsLang Polynomial.X Bᶜ ∈ P := eq.symm ▸ exists_bound _ (P_compl h)
  have q : FPPred (fun z => z∈polyExistsLang Polynomial.X Bᶜ) := exists_decisionFn_of_mem_P bad
  exact q.not.of_iff (fun z => by simp [mem_polyExistsLang])

theorem graph_P (eq : P=NP) (fast : Fast E) : graph E ∈ P := by
  let D : Language := {w | ¬(E (pairFst (pairFst w)) (pairSnd w) ∧
    earlier (pairSnd w) (pairSnd (pairFst w)))}
  have v := fast (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP
  have test := before_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  have ok : D∈P := FPPred.mem_P (v.and test).not
  apply FPPred.mem_P
  apply ((fast pairFst_mem_FP pairSnd_mem_FP).and (universal eq ok)).of_iff
  intro z
  simp only [D,graph,Set.mem_ofPred_eq,Least,pairFst_pair,pairSnd_pair]
  apply and_congr_right
  intro _
  exact ⟨fun p w a e => p w ((smaller e).trans (pairSnd_length_le z)) ⟨a,e⟩,
    fun h w _ e => h w e.1 e.2⟩

theorem compress_fp (law : Equivalence E) (eq : P=NP) (fast : Fast E) :
    choose E law∈FP := by
  obtain ⟨f,p,works⟩ := ReturnSearch.selector eq Polynomial.X (graph_P eq fast)
  apply mem_FP_of_eq p
  intro x
  have member : x ∈ polyExistsLang Polynomial.X (graph E) := by
    rw [mem_polyExistsLang]
    refine ⟨choose E law x,?_,?_⟩
    · rw [Polynomial.eval_X];exact min_size E law x x (law.refl x)
    · simp only [graph,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
      exact chosen _ _ _
  have safe := (works x member).2
  simp only [graph,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] at safe
  exact unique E safe (chosen E law x)

end
end Elevator.Paper.Representative
#print axioms Elevator.Paper.Representative.compress_fp
