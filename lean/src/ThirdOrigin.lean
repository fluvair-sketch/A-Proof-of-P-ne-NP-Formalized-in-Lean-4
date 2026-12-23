import ThirdNeighborBridge

/-! A final write can be ruled out by correctness on a DIFFERENT
negative input. Only the four fields of the action lookup are matched.
The input position, old output position of the counterfactual frame,
the rest of memory and the time need not be the same. The actual
publication has to survive until a real halt. -/
namespace CoastlineQ.Origin
open Complexity Complexity.TM Elevator.Third
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

variable {M : TM 1} {L : Language} {x : List Bool} {j r : ℕ}
def reliable (M : TM 1) (L : Language) :=
  ∀ x, x∉L → ¬Verdict M x true

theorem sound (ok : Elevator.History.Correct M L) : reliable M L := by
  intro x no yes
  have neg : Verdict M x false := Tail.outcome ok (iff_of_false no Bool.false_ne_true)
  exact Bool.false_ne_true (unique neg yes)

def survives (M : TM 1) (x : List Bool) (j r : ℕ) :=
  ∀ k, j≤k → k<r → (run M x k).output.head≠1

theorem stable (l : j≤r) (h : survives M x j r) :
    (run M x r).output.cells 1=(run M x j).output.cells 1 := by
  induction r, l using Nat.le_induction with
  | base => rfl
  | succ r le ih =>
    have prev := ih (fun k a b => h _ a (by omega))
    have miss := h r le (Nat.lt_succ_self r)
    by_cases stop : M.halted (run M x r)
    · rw [after _ _ (Nat.le_succ _) stop];exact prev
    have v := (exactLocalStep (on_time _ _ _ stop).2.1 rfl).2.2 (.out 1)
    change (run M x (r+1)).output.cells 1=_
    rw [show (run M x (r+1)).output.cells 1=_ from v]
    change (if (run M x r).output.head≠0 ∧ 1=(run M x r).output.head then
      (M.δ (run M x r).state (read M x r) (fun _ => ((run M x r).work 0).read)
        (run M x r).output.read).2.2.1.toΓ else (run M x r).output.cells 1)=_
    rw [ite_eq_right (show ¬((run M x r).output.head≠0 ∧ 1=(run M x r).output.head)
      from fun z => miss z.2.symm)]
    exact prev

def represents (M : TM 1) (L : Language) (q : M.Q) (si sw so : Γ) :=
  ∃ (x : List Bool) (j r : ℕ), x∉L ∧ j<r ∧ M.halted (run M x r) ∧
    (run M x j).state=q ∧ read M x j=si ∧ ((run M x j).work 0).read=sw ∧
    (run M x j).output.read=so ∧ (run M x j).output.head=1 ∧ survives M x (j+1) r

theorem excludes (right : reliable M L) {q : M.Q} {si sw so : Γ}
    (go : q≠M.qhalt) (source : represents M L q si sw so) :
    (M.δ q si (fun _ => sw) so).2.2.1.toΓ≠Γ.one := by
  rintro one
  obtain ⟨u,t,k,no,lt,halt,s,i,a,b,h,last⟩ := source
  have moving : ¬M.halted (run M u t) := fun e => go (s.symm.trans e)
  have p := (exactLocalStep (on_time _ _ _ moving).2.1 rfl).2.2 (.out 1)
  apply right u no
  refine ⟨k,halt,?_⟩
  rw [stable lt last,show (run M u (t+1)).output.cells 1=_ from p]
  change (if (run M u t).output.head≠0 ∧ 1=(run M u t).output.head then
    (M.δ (run M u t).state (read M u t) (fun _ => ((run M u t).work 0).read)
      (run M u t).output.read).2.2.1.toΓ else (run M u t).output.cells 1)=Γ.one
  rw [ite_eq_left (show (run M u t).output.head≠0 ∧ 1=(run M u t).output.head by omega),s,i,a,b]
  exact one

/-- The actual input head on the empty companion is at 1. On
input 01 a counterfactual head at 3 sees the same blank letter. -/
theorem empty (b : Bool) :
    represents (Neighbor.machine b) Neighbor.inputTask (⟨1,by decide⟩ : Fin 5)
      Γ.blank Γ.blank Γ.blank := by
  let F := Neighbor.machine b
  obtain ⟨c,runC,stop,_⟩ := Neighbor.actual b []
  have endAt : F.halted (run F [] 2) := by
    rw [show run F [] 2=c from sim _ runC]
    exact stop
  refine ⟨[],1,2,fun h => Bool.false_ne_true h,by decide,endAt,?_,?_,?_,?_,?_,?_⟩
  all_goals first | rfl | (intro k a z;omega)

theorem empty_matters {b : Bool} (ok : Elevator.History.Correct (Neighbor.machine b) Neighbor.inputTask) :
    b=false := by
  have e := excludes (sound ok) (by exact fun v => (by decide : (1:ℕ)≠2) (congrArg Fin.val v))
    (empty b)
  cases b
  · rfl
  · exact False.elim (e rfl)

end
end CoastlineQ.Origin
#print axioms CoastlineQ.Origin.excludes
#print axioms CoastlineQ.Origin.empty_matters
