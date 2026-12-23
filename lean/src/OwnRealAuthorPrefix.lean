import OwnRealAuthorData

/-! The first forward block, retaining all deferred control fields.
The prefix of m complete triples replaces the initial carry entries
by the moves of those heads actually present in block one. -/
namespace CoastlineQ.Own.RealAuthor
open Complexity Complexity.TM Complexity.NTM.SingleTape
open Macro (Physical atStep)
open ScatterForward (Boundary carry)
noncomputable section

variable {k : ℕ} {Q : Type}
abbrev Actions (k : ℕ) := Fin k → Γw × Dir3

def flags (c : Cfg k Q) (f : Actions k) (d : Dir3) (i : Fin k) :=
  decide ((c.work i).head=1 ∧ (f i).2=d)

def right (c : Cfg k Q) (f : Actions k) (m : ℕ) (i : Fin k) :=
  if i.val<m then flags c f .right i else decide ((c.work i).head=0 ∧ (f i).2=Dir3.right)

def left (c : Cfg k Q) (f : Actions k) (m : ℕ) (i : Fin k) :=
  if i.val<m then flags c f .left i else false

private theorem change {c : Cfg k Q} {f : Actions k} {m : ℕ} (j : Fin k)
    (eq : j.val=m) (rc lm : Fin k → Bool)
    (hit : rc j=flags c f .right j ∧ lm j=flags c f .left j)
    (elsewhere : ∀ i, i≠j → rc i=right c f m i ∧ lm i=left c f m i) :
    rc=right c f (m+1) ∧ lm=left c f (m+1) := by
  have point (i : Fin k) : rc i=right c f (m+1) i ∧ lm i=left c f (m+1) i := by
    by_cases same : i=j
    · subst i
      simpa only [right,left,ite_eq_left (show j.val<m+1 by omega)] using hit
    have ne : i.val≠j.val := fun h => same (Fin.ext h)
    have lt : i.val<m+1 ↔ i.val<m := by omega
    simpa only [right,left,lt] using elsewhere _ same
  exact ⟨funext fun i => (point i).1,funext fun i => (point i).2⟩

variable {N : NTM k} {c : Cfg k N.Q} {M : ℕ} {z : Physical N} {f : Actions k}
    {q : N.Q} {g : Γw × Dir3} {d : Dir3} {a b : Γ}

theorem through (start : Boundary N c M 1 f z) (old : 1≤M)
    (init : z.state=SimQ.scatter1 (q,f,g,d,a,b,(0,0),carry (N:=N) c f 1,fun _ => false,false,false))
    (m : ℕ) (lt : m<k) :
    let u := atStep N z (3*m)
    u.state=SimQ.scatter1 (q,f,g,d,a,b,((⟨m,lt⟩ : Fin k).castSucc,0),
      right c f m,left c f m,false,false) ∧ u.input=z.input ∧ u.output=z.output := by
  induction m with
  | zero =>
    have e : right c f 0 = carry (N:=N) c f 1 := by funext i;simp [right,carry]
    have l : left c f 0 = fun _ => false := by funext i;simp [left]
    dsimp only
    rw [Nat.mul_zero,e,l]
    exact ⟨init,rfl,rfl⟩
  | succ m ih =>
    have hk : m<k := by omega
    let u := atStep N z (3*m)
    let j : Fin k := ⟨m,hk⟩
    let rc := right c f m
    let lm := left c f m
    obtain ⟨state,inp,out⟩ := ih hk
    have slot := start.slot le_rfl old m hk
    have r0 : rc j=decide ((c.work j).head=0 ∧ (f j).2=.right) := by simp [rc,right,j]
    have l0 : lm j=false := by simp [lm,left,j]
    dsimp only
    rw [Nat.mul_succ,ScatterForward.plus]
    have result (w : Tape) (r l : Fin k → Bool)
        (path : atStep N u 3 = ⟨SimQ.scatter1 (q,f,g,d,a,b,
          (⟨if m+1<k then m+1 else 0,by split <;> omega⟩,0),r,l,false,false),
            u.input,fun _ => w,u.output⟩)
        (current : r j=flags c f .right j ∧ l j=flags c f .left j)
        (stay : ∀ i, i≠j → r i=rc i ∧ l i=lm i) :
        (atStep N u 3).state=SimQ.scatter1 (q,f,g,d,a,b,((⟨m+1,lt⟩ : Fin k).castSucc,0),
          right c f (m+1),left c f (m+1),false,false) ∧
          (atStep N u 3).input=z.input ∧ (atStep N u 3).output=z.output := by
      obtain ⟨er,el⟩ := change (m:=m) j rfl r l current stay
      rw [path]
      simp only [ite_eq_left lt,er,el]
      exact ⟨rfl,inp,out⟩
    by_cases head : (c.work j).head=1
    · cases dir : (f j).2 with
      | left =>
        obtain ⟨w,path,_⟩ := scatter1_tape_head_left N false c 1 M le_rfl old m hk
          q f g d a b rc lm u state slot.head slot.inv head dir slot.input slot.output
        exact result w rc (Function.update lm j true) path (by simp [flags,head,dir,r0])
          (fun _ ne => ⟨rfl,Function.update_of_ne ne _ _⟩)
      | stay =>
        obtain ⟨w,path,_⟩ := scatter1_tape_head_stay N false c 1 M le_rfl old m hk
          q f g d a b rc lm u state slot.head slot.inv head dir slot.input slot.output
        exact result w rc lm path (by simp [flags,head,dir,r0,l0]) (fun _ _ => ⟨rfl,rfl⟩)
      | right =>
        obtain ⟨w,path,_⟩ := scatter1_tape_head_right N false c 1 M le_rfl old m hk
          q f g d a b rc lm u state slot.head slot.inv head dir slot.input slot.output
        exact result w (Function.update rc j true) lm path (by simp [flags,head,dir,l0])
          (fun _ ne => ⟨Function.update_of_ne ne _ _,rfl⟩)
    by_cases deposit : (c.work j).head=0 ∧ (f j).2=.right
    · obtain ⟨w,path,_⟩ := scatter1_tape_deposit N false c 1 M le_rfl old m hk
        q f g d a b rc lm u state slot.head slot.inv deposit (r0.trans (decide_eq_true deposit))
        slot.input slot.output
      exact result w (Function.update rc j false) lm path (by simp [flags,head,l0])
        (fun _ ne => ⟨Function.update_of_ne ne _ _,rfl⟩)
    obtain ⟨w,path,_⟩ := scatter1_tape_nohead N false c 1 M le_rfl old m hk
      q f g d a b rc lm u state slot.head slot.inv head deposit r0 slot.input slot.output
    exact result w rc lm path (by rw [r0,decide_eq_false deposit,l0];simp [flags,head])
      (fun _ _ => ⟨rfl,rfl⟩)

end
end CoastlineQ.Own.RealAuthor
#print axioms CoastlineQ.Own.RealAuthor.through
