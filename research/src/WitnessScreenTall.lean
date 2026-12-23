import WitnessScreenView

/-! Explicit arbitrarily long instances failing the profile-only
test. The same length and observation comparison is retained. -/
namespace Elevator.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

def padding (m : ℕ) : CNF := List.replicate m [Lit.pos 0]

theorem sat (m : ℕ) : (padding m).Satisfiable := by
  apply (CNF.satisfiable_iff_functionSatisfiable_internal _).mpr
  refine ⟨fun _ => true,List.all_eq_true.mpr ?_⟩
  intro c hc
  have eq := (List.mem_replicate.mp hc).2
  rw [eq];rfl

theorem space (m q : ℕ) :
    m≤(CNF.encode (CNF.to3Aux q (rear (padding m))).1).length := by
  induction m generalizing q with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have e : rear (padding (m+1))=[Lit.pos 6,Lit.pos 14]::rear (padding m) := by
      rw [padding,List.replicate_succ];rfl
    rw [e,CNF.to3Aux]
    simp only [Clause.to3CNF,List.cons_append,List.nil_append,CNF.encode_cons,List.length_append,
      List.length_cons,List.length_nil]
    have g := ih (q+Clause.tseitinFreshCount [Lit.pos 6,Lit.pos 14])
    omega

theorem unbounded (m : ℕ) (b : Bool) : m<(board b (padding m)).length := by
  have h : m≤(rest (padding m)).encode.length := space _ _
  rw [board,Static.pack,pair_length,fixed,tail,CNF.encode_append,CNF.encode_append,
    List.length_append,List.length_append]
  omega

theorem unavoidable (L : Language) (p : limited L) (m : ℕ) :
    let φ := padding m
    reports (board false φ) (board true φ) ∧
    (board false φ).length=(board true φ).length ∧
    (∀ b, m<(board b φ).length ∧ ¬Outside.onWall (board b φ)) ∧
    board false φ∈Circuit.closed ∧ board true φ∉Circuit.closed ∧
    (∃ b, Outside.mistake L (board b φ)) ∧ Outside.mistake Wall.control (board true φ) := by
  intro φ
  have truth : φ.Satisfiable := sat m
  refine ⟨twins φ,same_size φ,fun b => ⟨unbounded _ _,outside _ _⟩,
    (language _ _).mpr (by simp),fun h => (language _ _).mp h ⟨rfl,truth⟩,
    ?_,(mismatch _ _).mpr ⟨rfl,truth⟩⟩
  exact (must_fail p truth).elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)

end
end Elevator.Screen
#print axioms Elevator.Screen.unavoidable
