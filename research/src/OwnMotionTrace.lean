import OwnFlow
import OwnChanges
import Complexitylib.Models.TuringMachine.SpaceTime.Internal.Reachability

/-! A projected trajectory really is an inductive invariant of
the original checker. Every old state in the same color class has
the same projected transition and the same writes and moves. -/
namespace CoastlineQ.Own.Motion
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section
variable {M : TM 1} {T t B R d : ℕ} {c f : Cfg 1 M.Q} {F : Model M}

def ctrl (M : TM 1) (c : Cfg 1 M.Q) (t : ℕ) := viewMeta (frame M c t)
def data (M : TM 1) (c : Cfg 1 M.Q) (t : ℕ) := viewCell (frame M c t)

def same (F : Model M) (m n : Meta M.Q) :=
  F.color m.state=F.color n.state ∧ m.inputHead=n.inputHead ∧
    m.workHead=n.workHead ∧ m.outHead=n.outHead

def watch (R : ℕ) :=
  (Finset.range (R+1)).image Writable.work ∪ (Finset.range (R+1)).image Writable.out

theorem watch_size (R : ℕ) : (watch R).card≤2*(R+1) := by
  apply (Finset.card_union_le _ _).trans
  have h := Finset.card_image_le (s:=Finset.range (R+1)) (f:=Writable.work)
  have g := Finset.card_image_le (s:=Finset.range (R+1)) (f:=Writable.out)
  rw [Finset.card_range] at h g
  omega

theorem member (a : Writable) : a∈watch R ↔ index a≤R := by
  cases a <;> simp [watch,index]

def test (F : Model M) (c : Cfg 1 M.Q) (T R : ℕ) : Frame M where
  state t m := t≤T ∧ same F m (ctrl M c t)
  cell t _ a v := a∈watch R → v=data M c t a

theorem path (p : M.reachesIn T c f) (u : t≤T) :
    M.reachesIn t c (frame M c t) := by
  obtain ⟨q,h,_⟩ := TM.reachesIn_prefix_internal p u
  have eq : frame M c t=q := Elevator.Third.sim M h
  rwa [eq]

theorem advance (p : M.reachesIn T c f) (u : t<T) :
    M.step (frame M c t)=some (frame M c (t+1)) := by
  obtain ⟨q,h,g⟩ := TM.reachesIn_prefix_internal p u.le
  have eq : frame M c t=q := Elevator.Third.sim M h
  have l : T-t=(T-t-1)+1 := by omega
  rw [l] at g
  cases g with
  | step s _ =>
    rw [tick,eq,Elevator.Third.tick,s]
    rfl

theorem natural (p : M.reachesIn T c f) (a : metaAtMost B (viewMeta c)) (u : t≤T) :
    metaAtMost (B+t) (ctrl M c t) :=
  probeExactRadius ((probeExact_iff _ _ _ _).mpr (path p u)) a

theorem end_only (p : M.reachesIn T c f) (u : t≤T)
    (h : (ctrl M c t).state=M.qhalt) : t=T :=
  le_antisymm u (le_of_not_gt (fun lt => M.state_ne_qhalt_of_step (advance p lt) h))

theorem match_step (good : Correct F) (I : ℕ → Γ) (m n : Meta M.Q)
    (a : same F m n) (go : m.state≠M.qhalt) (w o : Γ) :
    same F (nextMeta M I m w o) (nextMeta M I n w o) ∧
      ∀ r v, nextCell M I m w o r v=nextCell M I n w o r v := by
  obtain ⟨e,i,u,v⟩ := a
  obtain ⟨first,last⟩ := good.same _ _ (I n.inputHead) w o e go
  constructor
  · simp only [same,nextMeta,i,u,v,first,last,and_self]
  intro r l
  cases r <;> simp only [nextCell,i,u,v,last]

theorem true_step (p : M.reachesIn T c f) (u : t<T) :
    let m := ctrl M c t
    let w := data M c t (.work m.workHead)
    let o := data M c t (.out m.outHead)
    ctrl M c (t+1)=nextMeta M c.input.cells m w o ∧
      ∀ a, data M c (t+1) a=nextCell M c.input.cells m w o a (data M c t a) :=
  (exactLocalStep (advance p u) (TM.input_cells_eq_of_reachesIn (path p u.le))).2

theorem valid (good : Correct F) (p : M.reachesIn T c f) (stop : M.halted f)
    (no : f.output.cells 1≠Γ.one) (room : radius M c T R) (pos : 1≤R) :
    Valid c d (test F c T R) where
  init := ⟨Nat.zero_le _,rfl,rfl,rfl,rfl⟩
  first := fun _ _ => rfl
  safe := by
    rintro t _ m ⟨l,e⟩ halt cell
    have last := end_only p l ((good.halted _ _ e.1).mp halt)
    subst t
    have bad : Γ.one=viewCell (frame M c T) (.out 1) :=
      cell ((member _).mpr pos)
    rw [show frame M c T=f from Elevator.Third.sim _ p] at bad
    exact no bad.symm
  step := by
    rintro t _ m ⟨l,e⟩ live w o work out
    have short : t<T := by
      apply lt_of_le_of_ne l
      intro h
      have ended : (ctrl M c t).state=M.qhalt := by
        rw [h,ctrl,show frame M c T=f from Elevator.Third.sim _ p]
        exact stop
      exact live ((good.halted _ _ e.1).mpr ended)
    obtain ⟨_,u,v⟩ := room _ l
    have hw := e.2.2.1
    have ho := e.2.2.2
    have wh : w=data M c t (.work (ctrl M c t).workHead) := by
      rw [←hw]
      exact work ((member _).mpr (hw.trans_le u))
    have oh : o=data M c t (.out (ctrl M c t).outHead) := by
      rw [←ho]
      exact out ((member _).mpr (ho.trans_le v))
    subst w o
    obtain ⟨next,write⟩ := true_step p short
    obtain ⟨s,h⟩ := match_step good c.input.cells _ _ e live
      (data M c t (.work (ctrl M c t).workHead)) (data M c t (.out (ctrl M c t).outHead))
    refine ⟨⟨short,?_⟩,?_⟩
    · rw [next];exact s
    intro a letter held mem
    rw [held mem,write,h]

theorem visible (a : metaAtMost B (viewMeta c)) (p : M.reachesIn T c f)
    {m : Meta M.Q} (h : t≤T) (eq : same F m (ctrl M c t)) : metaAtMost (B+t) m := by
  obtain ⟨i,w,o⟩ := natural p a h
  exact ⟨eq.2.1.trans_le i,eq.2.2.1.trans_le w,eq.2.2.2.trans_le o⟩

end
end CoastlineQ.Own.Motion
#print axioms CoastlineQ.Own.Motion.true_step
#print axioms CoastlineQ.Own.Motion.valid
