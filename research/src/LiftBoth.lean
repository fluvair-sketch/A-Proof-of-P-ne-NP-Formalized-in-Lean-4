import LiftSpeed
import MiddleBlind

/-! Two outputs from one middle input. Even the stronger requirement of
one unlabelled address table can be met on the two actual arms. Equal
address width forces the very same formula here, without any promise
about the format of z. -/
namespace KnotRoundTrip.Next.LiftAnswers
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Thread (best Built Public ports)
open Register (Gate)
open scoped Classical
noncomputable section

def emptyRows (z : W) := pair (pairFst z) []
def respond (z : W) := pair ((solve ∘ emptyRows) z) (solve z)
def arm (z : W) (s : Bool) := if s then rightBoard z else leftBoard z

theorem initial (m : State) : guards m 0=left m := by
  rcases m with ⟨l,r⟩;cases l <;> cases r <;> rfl

theorem cleared (z : W) : rightBoard (emptyRows z)=leftBoard z := by
  have n : size (emptyRows z)=0 := by unfold emptyRows size col;rw [pairSnd_pair];rfl
  have s : state (emptyRows z)=state z := by rw [state,emptyRows,pairFst_pair];rfl
  rw [rightBoard,expand,n,List.range_zero,List.flatMap_nil,List.append_nil,s,initial];rfl

theorem aligned (z : W) (e : Shores.span (leftBoard z)=Shores.span (rightBoard z)) :
    leftBoard z=rightBoard z := by
  have l : (leftBoard z).length=(rightBoard z).length := by unfold Shores.span at e;omega
  rw [rightBoard,expand,initial,CNF.encode_append,List.length_append] at l
  unfold leftBoard at l
  rw [rightBoard,expand,initial,CNF.encode_append]
  have h := List.eq_nil_of_length_eq_zero
    (show (CNF.encode ((List.range (size z)).flatMap (block z))).length=0 from by omega)
  rw [h,List.append_nil];rfl

theorem left_top (z : W) : best (leftBoard z) (solve (emptyRows z)) := by
  rw [←cleared];exact selected _

theorem same_board {z : W} (e : Shores.span (leftBoard z)=Shores.span (rightBoard z)) :
    solve (emptyRows z)=solve z :=
  (Thread.max_unique _).unique ((aligned z e) ▸ left_top z) (selected z)

theorem clear_fp : emptyRows∈FP := mem_FP_pair pairFst_mem_FP (constFn_mem_FP [])
theorem response_fp : respond∈FP := by
  unfold respond
  exact mem_FP_pair (mem_FP_comp clear_fp solve_fp) solve_fp

theorem both_top (z : W) :
    best (leftBoard z) (pairFst (respond z)) ∧ best (rightBoard z) (pairSnd (respond z)) := by
  rw [respond,pairFst_pair,pairSnd_pair,Function.comp_apply];exact ⟨left_top z,selected z⟩

def gate : Gate := fun z a => decide (a=solve (emptyRows z) ∨ a=solve z)

theorem public_gate : Public gate := by
  have c := mem_FP_comp pairFst_mem_FP clear_fp
  have v := Board.eq_fp pairSnd_mem_FP (mem_FP_comp c solve_fp)
  have w := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP solve_fp)
  exact (v.or w).of_iff fun _ => decide_eq_true_iff.symm

theorem optimum {z x a : W} (h : x=leftBoard z ∨ x=rightBoard z)
    (v : a∈ports x) : gate z a=true ↔ best x a := by
  rw [gate,decide_eq_true_iff]
  have eq := Thread.allowed.mp v
  rcases h with rfl|rfl
  · refine ⟨?_,fun t => .inl ((Thread.max_unique _).unique t (left_top _))⟩
    rintro (rfl|rfl)
    · exact left_top _
    rw [←same_board (eq.symm.trans (selected z).1.1)];exact left_top _
  refine ⟨?_,fun t => .inr ((Thread.max_unique _).unique t (selected _))⟩
  rintro (rfl|rfl)
  · rw [same_board ((left_top z).1.1.symm.trans eq)];exact selected _
  exact selected _

theorem optimal {g : W → W} (b : ∀ x, Built x (g x)) (z : W) (s : Bool) :
    let x := arm z s
    Plain.sound x (g x) (gate z) ∧ Plain.price x (g x) (gate z)=1 := by
  let x := arm z s
  have h : x=leftBoard z ∨ x=rightBoard z := by cases s;exact .inl rfl;exact .inr rfl
  apply (Plain.tight (b x) (gate z)).mpr
  intro a v
  apply Bool.eq_iff_iff.mpr
  rw [Thread.marked,decide_eq_true_iff,Thread.missing (b _)]
  exact optimum h v

/-- All information needed at the end lives on the public board. The
NP-completeness result for the initial task is used only on the left
side of compression. -/
theorem endpoint :
    NPComplete original ∧ Elevator.Middle.language∈P ∧ (compress∈FP ↔ P=NP) ∧
    respond∈FP ∧ Public gate ∧ (∀ z, best (rightBoard z) (solve z)) ∧
    ∀ q t, rawQuestion q t ↔ Shores.side (solve (compress (pair q t)))=true := by
  obtain ⟨a,b,c,_,_,h⟩ := independent_result
  exact ⟨a,b,c,response_fp,public_gate,selected,
    fun q t => (h q t).trans (Thread.answer (selected _)).1.symm⟩

end
end KnotRoundTrip.Next.LiftAnswers
