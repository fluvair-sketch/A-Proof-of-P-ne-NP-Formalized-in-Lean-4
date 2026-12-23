import KnotBraid
import KnotGenus

/-! What the actual switches and the original two prices imply.
No syntactic choice of a positive crossing is built into the program. -/
namespace KnotRoundTrip.Route
open VerifierLift VerifierLift.Loop VerifierLift.Orbit
open KnotRoundTrip.Shear KnotRoundTrip.Surface
open Complexity BarrierRoundTrip PNP
open Source (Word)
open scoped Classical
noncomputable section

variable {x w : Word}

def endPt (x w : Word) (t : Bool) := if t then w else root x

theorem real_swap (h : live x w) :
    endPt x w false ≠ endPt x w true ∧
    H x (root x) w ∧ Prow x w w ∧
    ∀ t, turn x (endPt x w t) w = endPt x w (!t) ∧
      turn x (turn x (endPt x w t) w) w=endPt x w t := by
  refine ⟨Ne.symm h.2,H_base.mpr h,explicit h,fun t => ⟨?_,twice _ _ _⟩⟩
  cases t <;> simp [endPt,turn,h.2]

theorem both_ways (x a w : Word) :
    (H x a w ↔ Prow x (turn x a w) w) ∧
    (Prow x a w ↔ H x (turn x a w) w) := by
  refine ⟨Loop.cell _ _ _,?_⟩
  rw [Loop.cell,twice]

/-- The forward switch is the same, and the return has the same
permutation in both cases. Reusing its lift or taking the inverse
gives a different linking number on the very same names. -/
theorem two_choices (h : live x w) (e : ℤ) (lift : B2.lifts true e) :
    (∀ t, turn x (endPt x w t) w = endPt x w (!t) ∧
      turn x (turn x (endPt x w t) w) w=endPt x w t) ∧
    B2.lifts true (-e) ∧ B2.links (e + -e) 0 ∧
    B2.links (e+e) e ∧ e%2=1 ∧ e≠0 := by
  have a := B2.same_lift lift
  have k := B2.inverse_lift lift
  exact ⟨(real_swap h).2.2.2,k.1,k.2,a.2.1,a.2.2.1,a.2.2.2.1⟩

theorem computable_example :
    (fun z : Word => turn (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z)) ∈ FP ∧
    simple ∈ P ∧ simple ∈ NP ∧ NPComplete challenge ∧
    (∀ x a w, Prow x a w ↔ H x (turn x a w) w) := by
  exact ⟨turn_fp,P_simple,P_subset_NP P_simple,complete,fun x a w => (both_ways _ _ _).2⟩

theorem exact_rows (eq : P=NP) :
    ∃ f ∈ FP, ∃ g ∈ FP, ∀ x a,
      (∀ w, H x a w ↔ Prow x (f (pair x a)) w) ∧
      (∀ w, Prow x a w ↔ H x (g (pair x a)) w) ∧
      g (pair x (f (pair x a)))=a ∧ f (pair x (g (pair x a)))=a := by
  obtain ⟨f,hf,g,hg,spec⟩ := uniform_iff.mpr eq
  refine ⟨f,hf,g,hg,fun x a => ?_⟩
  rw [(spec x a).1,(spec x a).2,(spec _ _).2,(spec _ _).1,
    Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  exact ⟨fun w => by rw [row],fun w => by rw [inverse_row],rfl,rfl⟩

theorem actual_flat (x : Word) :
    supported x (clock x) ∧ genus x (clock x)=0 ∧
    YB ((profile x).frame.D (clock x)) ∧ defectRank ((profile x).frame.D (clock x))=0 := by
  have hp : supported x (clock x) := (profile x).outside
  have g := ((full_cycle hp (sizes x).2).2.1).mpr rfl
  rw [(geometry hp).2.1] at g
  have z : genus x (clock x)=0 := by omega
  exact ⟨hp,z,(flat hp).1.mpr z,by rw [(failure_rank hp).1,z,mul_zero]⟩

theorem copy (x : Word) :
    pairSnd ∈ FP ∧ errors pairSnd x=matrix x ∧ debt pairSnd x=count x ∧
    YB (errors pairSnd x) ∧ defectRank (errors pairSnd x)=0 := by
  have e : errors pairSnd x=matrix x := by
    have p : (fun a => Prow x (pairSnd (pair x a)))=Prow x := by funext a;rw [pairSnd_pair]
    rw [errors,p,raw_sub]
  have z : obstruction (errors pairSnd x)=0 := by
    rw [e,obstruction,fixed,fixed,sub_self]
  exact ⟨pairSnd_mem_FP,e,copy_debt x,(criterion _).mpr z,by rw [rank_formula,z];simp⟩

/-- The root column is empty for every proposal. Consequently the
unreduced switch on ALL named real coordinates fails unique extension
over a curl, including for a completely correct row reader. -/
theorem no_curl (f : Word → Word) (x : Word) : ¬UniqueCurl (errors f x) := by
  let i := name x (root x)
  have col : ∀ j, errors f x j i=0 := by
    intro j
    have empty : ¬live x (root x) := fun e => e.2 rfl
    by_cases hj : inside x j
    · obtain ⟨a,ha,rfl⟩ := hj
      unfold i
      rw [charged_entries _ ha (base x).1]
      simp [indicator,H,Prow,empty]
    · simp [errors,square,hj]
  intro h
  have eq : (errors f x).mulVec (Pi.single i 1) = (errors f x).mulVec 0 := by
    rw [Matrix.mulVec_single_one,Matrix.mulVec_zero]
    exact funext col
  have t := congrFun ((curl_iff _).mp h eq) i
  simp at t

/-- A theorem about the identical prescribed histories. Only the
second line uses a separate precision check. The rank appears with a
factor of one half in the extra price. -/
theorem two_prices (s : Weaving.Supply) {p : Equiv.Perm (SlotX x)}
    (hp : supported x p) {q : ℕ} (hq : 2*(3*Shores.span x)+1 ≤ q) :
    IsLeast {a | ∃ u : ArithmeticTransfer.Joint s (Shores.span x), u.run=route x p ∧
      u.precise q ∧ u.charge q=a} (q*2^(3*Shores.span x)) ∧
    IsLeast {a | ∃ u : ArithmeticTransfer.Joint s (Shores.span x), u.run=route x p ∧
      u.precise q ∧ Separate u.toBook q ∧ u.charge q=a}
        (q*(2^(3*Shores.span x) + defectRank ((profile x).frame.D p)/2)) := by
  have e : defectRank ((profile x).frame.D p)/2 = 2*genus x p := by
    rw [(failure_rank hp).1];omega
  rw [e]
  exact prices s hp hq

end
end KnotRoundTrip.Route
