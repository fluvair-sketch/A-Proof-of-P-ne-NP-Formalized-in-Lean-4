import LeafProduct

/-! DP here means differences of two NP languages, under the
ordinary uniform polynomial-time many-one reductions of the library.
It is neither a deterministic time class nor NP intersect coNP. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

def DP : Set Language := {L | ∃ A∈NP, ∃ B∈NP, L=A \ B}
def DPComplete (L : Language) := L∈DP ∧ ∀ D∈DP, D ≤ₚ L
def decision (M : TM k) : Language :=
  {z | z∈Row.legal ∧ 6≤N z ∧ pivotal M Row.legal z (stop z)}
theorem description (M : TM k) (z : W) :
    z∈decision M ↔ gated z∈SAT.language ∧ flipWord z false∉SAT.language := by
  change (z∈Row.legal ∧ 6≤N z ∧ pivotal M Row.legal z (stop z)) ↔ _
  rw [←and_assoc,←canonical_iff]
  by_cases h : canonical z
  · rw [and_iff_right h,decisive M h,gated,ite_eq_left h]
  rw [gated,ite_eq_right h]
  exact iff_of_false (fun p => h p.1) (fun p => Twin.no p.1)
theorem upper (M : TM k) : decision M∈DP :=
  ⟨_,mem_NP_preimage gated_fp SAT.language_mem_NP,
   _,mem_NP_preimage (alter false) SAT.language_mem_NP,Set.ext (description M)⟩

theorem actual (M : TM k) (u v : W) :
    exhibit u v false∈decision M ↔ u∈SAT.language ∧ v∉SAT.language := by
  have q := (canonical_iff _).mp (valid (stem u v) false)
  exact (and_iff_right q.1).trans ((and_iff_right q.2).trans (hinge M u v))

theorem complete (M : TM k) : DPComplete (decision M) := by
  refine ⟨upper M,?_⟩
  rintro _ ⟨A,h,B,p,rfl⟩
  obtain ⟨u,f,a⟩ := SAT.NPHard_language A h
  obtain ⟨v,g,b⟩ := SAT.NPHard_language B p
  refine ⟨_,exhibit_fp false f g,fun z => ?_⟩
  rw [actual,Set.mem_diff,a,b]

theorem identical (M : TM k) (R : TM n) : decision M=decision R := by
  ext z;rw [description,description]
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
