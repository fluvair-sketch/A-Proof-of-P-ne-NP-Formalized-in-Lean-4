import OwnRealAuthorPrefix

/-! Process the head flag of the last tape in block one. All three
head directions set the real write flag and leave the as yet unvisited
high symbol intact, even when the marker itself is cleared. -/
namespace CoastlineQ.Own.RealAuthor
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open Macro (Physical atStep)
open ScatterForward (Boundary carry)
noncomputable section

variable {j : ℕ} {Q : Type}

private theorem full (c : Cfg (j+1) Q) (f : Actions (j+1)) (r l : Fin (j+1) → Bool)
    (hit : r (Fin.last j) = flags c f .right (Fin.last j) ∧
      l (Fin.last j) = flags c f .left (Fin.last j))
    (rest : ∀ i, i≠Fin.last j → r i=right c f j i ∧ l i=left c f j i) :
    r=flags c f .right ∧ l=flags c f .left := by
  have same (i : Fin (j+1)) : r i=flags c f .right i ∧ l i=flags c f .left i := by
    by_cases e : i=Fin.last j
    · subst i
      exact hit
    have low : i.val<j := by
      have ne : i.val ≠ j := fun g => e (Fin.ext g)
      omega
    simpa only [right,left,ite_eq_left low] using rest i e
  exact ⟨funext fun i => (same i).1,funext fun i => (same i).2⟩

private theorem highZero (x : Γ) (no : x≠Γ.one) : (encSymΓ x).1=Γ.zero := by
  cases x <;> first | rfl | exact (no rfl).elim

variable {N : NTM (j+1)} {c : Cfg (j+1) N.Q} {M : ℕ} {z : Physical N} {f : Actions (j+1)}
    {q : N.Q} {g : Γw × Dir3} {d : Dir3} {a b : Γ}

theorem slot (start : Boundary N c M 1 f z) (old : 1≤M)
    (init : z.state=SimQ.scatter1 (q,f,g,d,a,b,(0,0),carry (N:=N) c f 1,fun _ => false,false,false))
    (head : (c.work (Fin.last j)).head=1) (prior : (c.work (Fin.last j)).cells 1≠Γ.one) :
    let y := atStep N z (3*j+1)
    y.state=SimQ.scatter1 (q,f,g,d,a,b,Author.highSlot j,
      flags c f .right,flags c f .left,true,false) ∧
      y.input=z.input ∧ y.output=z.output ∧ (y.work 0).head=verdictAddr j ∧
      (y.work 0).read=Γ.zero := by
  let u := atStep N z (3*j)
  let rc := right c f j
  let lm := left c f j
  let h := Fin.last j
  have frame := start.slot le_rfl old j (Nat.lt_succ_self _)
  obtain ⟨st,input,output⟩ := through start old init j (Nat.lt_succ_self _)
  have r0 : rc h=false := by simp [rc,h,right,head]
  have l0 : lm h=false := by simp [lm,h,left]
  have hot := frame.inv.oldTape h le_rfl
  have one : (u.work 0).read=Γ.one := by
    rw [Tape.read,frame.head]
    exact hot.1.trans (ite_eq_left (show (c.work h).head=1 from head))
  have place : (u.work 0).head+1=verdictAddr j := by
    rw [frame.head,verdictAddr_eq]
    rfl
  have zero : (u.work 0).cells (verdictAddr j)=Γ.zero := by
    rw [verdictAddr_eq,hot.2.1]
    exact highZero _ prior
  dsimp only
  rw [ScatterForward.plus]
  have finish (r l : Fin (j+1) → Bool) (w : Tape)
      (step : atStep N u 1 = ⟨SimQ.scatter1 (q,f,g,d,a,b,Author.highSlot j,r,l,true,false),
        u.input,fun _ => w,u.output⟩)
      (current : r h=flags c f .right h ∧ l h=flags c f .left h)
      (rest : ∀ i, i≠h → r i=rc i ∧ l i=lm i) (pos : w.head=verdictAddr j)
      (letter : w.cells (verdictAddr j)=Γ.zero) :
      (atStep N u 1).state=SimQ.scatter1 (q,f,g,d,a,b,Author.highSlot j,
        flags c f .right,flags c f .left,true,false) ∧
      (atStep N u 1).input=z.input ∧ (atStep N u 1).output=z.output ∧
      ((atStep N u 1).work 0).head=verdictAddr j ∧ ((atStep N u 1).work 0).read=Γ.zero := by
    obtain ⟨er,el⟩ := full c f r l current rest
    rw [step,er,el]
    exact ⟨rfl,input,output,pos,by change w.cells w.head=Γ.zero;rw [pos,letter]⟩
  cases dir : (f (Fin.last j)).2 with
  | stay =>
    have step := scatter1_head_slot0_stay N false q f g d a b j (Nat.lt_succ_self _) rc lm
      false false u st one dir frame.input frame.output
    exact finish rc lm _ step (by rw [r0,l0];simp [flags,h,head,dir])
      (fun _ _ => ⟨rfl,rfl⟩) place zero
  | left =>
    have step := scatter1_head_slot0_left N false q f g d a b j (Nat.lt_succ_self _) rc lm
      false false u st one dir frame.input frame.output
    exact finish rc (Function.update lm h true) _ step (by rw [r0];simp [flags,h,head,dir])
      (fun _ e => ⟨rfl,Function.update_of_ne e _ _⟩) place zero
  | right =>
    have gt : 1≤(u.work 0).head := by unfold verdictAddr at place;omega
    have step := scatter1_head_slot0_right N false q f g d a b j (Nat.lt_succ_self _) rc lm
      false false u st one dir gt frame.input frame.output
    refine finish (Function.update rc h true) lm _ step (by rw [l0];simp [flags,h,head,dir])
      (fun _ e => ⟨Function.update_of_ne e _ _,rfl⟩) place ?_
    exact (Function.update_of_ne (show verdictAddr j≠(u.work 0).head by omega) _ _).trans zero

end
end CoastlineQ.Own.RealAuthor
#print axioms CoastlineQ.Own.RealAuthor.slot
