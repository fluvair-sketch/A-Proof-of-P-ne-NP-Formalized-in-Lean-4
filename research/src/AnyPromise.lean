import AnyWitness

/-! If one insists on an FP map to genuine middle boards on both polarities, and *any* valid reply must reveal the source answer, then negative instances already have ordinary polynomial certificates. Allow a fallback for a genuine negative board. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Scope.Arity (permits word)
open Elevator.Middle (asks)
variable {f : W → W}
def response (z w : W) := (asks z ∧ permits z w) ∨ (¬asks z ∧ w=[])
def image : Language := {z | ∃ x, z=word x}
theorem real_hard : SAT.language ≤ₚ image :=
  ⟨_,entry_fp,fun x => (certified x).symm⟩

theorem total (e : z∈image) : ∃ w, w.length≤z.length ∧ response z w := by
  obtain ⟨x,rfl⟩ := e
  by_cases p : asks (word x)
  · obtain ⟨w,q⟩ := (ThreeSAT.mem_language_iff_witness x).mp ((Scope.Arity.meaning x).mp p)
    have a := Scope.Arity.short_enough x
    have b := ThreeSAT.witness_length_le _ _ q
    unfold Shores.span at a
    exact ⟨w,by omega,.inl ⟨p,(Scope.Arity.tests x w).mpr q⟩⟩
  exact ⟨[],Nat.zero_le _,.inr ⟨p,rfl⟩⟩
theorem check_response {g : W → W} (t : f∈FP) (u : g∈FP) :
    FPPred (fun z => response (f z) (g z)) := by
  have y := Elevator.Middle.test_fp.comp t
  exact (y.and (Scope.Arity.permit_fp t u)).or
    (y.not.and (Board.eq_fp u (constFn_mem_FP [])))

theorem genuine_both {L : Language}
    (t : f∈FP) (p : ∀ x, f x∈image) (judge : L∈P)
    (correct : ∀ x w, response (f x) w → (pair x w∈L ↔ x∈SAT.language)) :
    NP=coNP := by
  obtain ⟨q,bound⟩ := Cobham.output_length_poly_of_mem_FP t
  let V : Language := {z | response (f (pairFst z)) (pairSnd z) ∧ z∉L}
  have yes : FPPred (fun z => z∈L) := exists_decisionFn_of_mem_P judge
  have cheap : V∈P := ((check_response (mem_FP_comp pairFst_mem_FP t) pairSnd_mem_FP).and yes.not).mem_P
  have e : SAT.languageᶜ=polyExistsLang q V := by
    ext x
    rw [Set.mem_compl_iff,mem_polyExistsLang]
    simp only [V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
    refine ⟨fun a => ?_,fun ⟨w,_,g,d⟩ h => d ((correct x w g).mpr h)⟩
    obtain ⟨w,l,g⟩ := total (p x)
    exact ⟨w,l.trans (bound x),g,fun d => a ((correct x w g).mp d)⟩
  apply SAT.NPComplete_language.mem_coNP_iff_NP_eq_coNP.mp
  change SAT.languageᶜ∈NP
  rw [e]
  exact BarrierRoundTrip.exists_bound _ cheap

/-- The false board is a legal positive P input, yet offers no
    global response. Failure off-promise never needs to be detected. -/
theorem fake (u : x∉SAT.language) :
    asks (start x) ∧ start x∉image ∧ ¬∃ w, response (start x) w := by
  refine ⟨offered x,fun t => u ((certified x).mp t),?_⟩
  rintro ⟨w,(⟨_,q⟩|⟨k,_⟩)⟩
  · exact u ((true_here x).mp ⟨w,q⟩)
  exact k (offered x)

end
end KnotRoundTrip.Next.AnyTicket
