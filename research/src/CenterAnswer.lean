import CenterClass
import TwinOnly

/-! Exact information criterion for predicting a future Boolean
answer. The complete middle input m is public. The candidate y is a
quantified future outcome, not part of the predictor's input. -/
namespace KnotRoundTrip.Next.Center
open Complexity BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section

def consistent (R L : Language) :=
  ∀ m u v, legal R m u → legal R m v → (u∈L ↔ v∈L)
def reads (R L H : Language) :=
  ∀ m y, legal R m y → (m∈H ↔ y∈L)
def boundedBy (R : Language) (p : Polynomial ℕ) :=
  ∀ m y, legal R m y → y.length≤p.eval m.length

variable {R L H : Language} {p : Polynomial ℕ}

theorem agrees (h : reads R L H) : consistent R L :=
  fun m u v a b => (h m u a).symm.trans (h m v b)

theorem possible (R L : Language) : (∃ H, reads R L H) ↔ consistent R L := by
  refine ⟨fun ⟨_,h⟩ => agrees h,fun f => ⟨{m | ∃ y, legal R m y ∧ y∈L},?_⟩⟩
  intro m y a
  exact ⟨fun ⟨u,q,h⟩ => (f m u y q a).mp h,fun t => ⟨y,a,t⟩⟩

/-- When there is a polynomial witness for the unfolding, collapse
makes the existence of a positive completion a P question on m. -/
theorem predict (h : boundedBy R p) (q : R∈NP) (l : L∈NP) (eq : P=NP) :
    (∃ H∈P, reads R L H) ↔ consistent R L := by
  refine ⟨fun ⟨_,_,v⟩ => agrees v,fun f => ?_⟩
  let T : Language := {z | z∈R ∧ pairSnd z∈L}
  have u : FPPred (fun z => z∈R) := exists_decisionFn_of_mem_P (by rw [eq];exact q)
  have v : FPPred (fun z => z∈L) := exists_decisionFn_of_mem_P (by rw [eq];exact l)
  have w : T∈P := FPPred.mem_P (u.and (v.comp pairSnd_mem_FP))
  refine ⟨polyExistsLang p T,by rw [eq];exact exists_bound _ w,?_⟩
  intro m y a
  simp only [mem_polyExistsLang,T,Set.mem_ofPred_eq,pairSnd_pair]
  exact ⟨fun ⟨t,_,e,b⟩ => (f m t y e a).mp b,fun v => ⟨y,h m y a,a,v⟩⟩

/-- A fixed public deterministic expansion followed by a P test
may be evaluated from the middle alone. No old input is needed. -/
theorem forecast {f : W → W} (e : f∈FP) (v : H∈P) :
    ∃ T∈P, ∀ m, m∈T ↔ f m∈H := ⟨_,mem_P_preimage e v,fun _ => Iff.rfl⟩

theorem twin_truth : reads Twin.paths SAT.ThreeSAT.language SAT.language := by
  intro m y e
  rcases Twin.alternatives.mp e with t|t
  · subst y;exact (Twin.same_answer _ _).symm
  subst y;exact (Twin.same_answer _ _).symm

/-- The original decision is constant on each fibre. The discarded
branch label cannot be recovered by any function, even unbounded. -/
theorem contrast :
    consistent Twin.paths SAT.ThreeSAT.language ∧
    (∀ m, ∀ f : W → Bool, ¬∀ i, f (Twin.press (Twin.text m i))=i) ∧
    (P=NP → ∃ H∈P, reads Twin.paths SAT.ThreeSAT.language H) := by
  refine ⟨agrees twin_truth,?_,fun e => ⟨_,Twin.question.1.mp e,twin_truth⟩⟩
  intro m f h
  have a := h false
  have b := h true
  rw [Twin.returns] at a b;exact Bool.false_ne_true (a.symm.trans b)

end
end KnotRoundTrip.Next.Center
