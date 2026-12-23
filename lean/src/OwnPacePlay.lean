import OwnPaceClock

/-! A disjoint decision bank reads the original word. The unary head
advances once at each simulated transition. If the machine stops first
the remaining ones are scanned without changing the output. -/
namespace CoastlineQ.Own.Pace
open Complexity Complexity.TM
open scoped Classical
noncomputable section
variable {j : ℕ}

def meter (g m : ℕ) : Tape := {regTape g with head:=m+1}

theorem meter_read (g m : ℕ) :
    (meter g m).read=if m<g then Γ.one else Γ.blank := by
  simp only [meter,Tape.read,regTape,regCells,Nat.succ_ne_zero,ite_false,Nat.succ_le_iff]

theorem meter_step (g m : ℕ) :
    (meter g m).writeAndMove (readBackWrite (meter g m).read).toΓ .right=meter g (m+1) := by
  have ne : (meter g m).read≠Γ.start := by rw [meter_read];split <;> decide
  rw [writeAndMove_readBack _ ne]
  rfl

theorem meter_start (g : ℕ) : (regTape g).read≠Γ.start := by
  change (meter g 0).read≠Γ.start
  rw [meter_read]
  split <;> decide

def writes (w : Fin (9+j) → Γ) (v : Fin j → Γw) (p : Fin (9+j)) :=
  if h : p.val<9 then readBackWrite (w p) else v (extraIdx p (Nat.le_of_not_gt h))
def moves (d : Fin j → Dir3) (p : Fin (9+j)) :=
  if h : p.val<9 then Dir3.right else d (extraIdx p (Nat.le_of_not_gt h))

theorem bank_extra (i : Fin j) : extraIdx (bank i) (by change 9≤9+i.val;omega)=i := by
  apply Fin.ext
  change 9+i.val-9=i.val
  omega

theorem bank_ge (i : Fin j) : ¬(bank i).val<9 := by
  change ¬9+i.val<9
  omega

def play (A : TM j) : TM (9+j) where
  Q := A.Q ⊕ Bool
  qstart := Sum.inr false
  qhalt := Sum.inr true
  δ s i w o := match s with
    | .inr _ =>
      (.inl A.qstart, fun r => readBackWrite (w r), readBackWrite o, moveLeftDir i,
        fun p => if p.val<9 then idleDir (w p) else moveLeftDir (w p), moveLeftDir o)
    | .inl q =>
      if q=A.qhalt then
        (if w (fuel j)=Γ.one then .inl q else .inr true,
          fun p => readBackWrite (w p), readBackWrite o, idleDir i,fun _ => .right,idleDir o)
      else
        let a := A.δ q i (fun r => w (bank r)) o
        (.inl a.1,writes w a.2.1,a.2.2.1,a.2.2.2.1,moves a.2.2.2.2.1,a.2.2.2.2.2)
  δ_right_of_start := by
    intro s i w o
    cases s with
    | inr _ =>
      refine ⟨moveLeftDir_right_of_start,fun r h => ?_,moveLeftDir_right_of_start⟩
      dsimp only
      split
      · exact idleDir_right_of_start h
      exact moveLeftDir_right_of_start h
    | inl q =>
      dsimp only
      split
      · exact ⟨idleDir_right_of_start,fun _ _ => rfl,idleDir_right_of_start⟩
      obtain ⟨a,b,c⟩ := A.δ_right_of_start q i (fun r => w (bank r)) o
      refine ⟨a,fun p h => ?_,c⟩
      dsimp only [moves]
      split
      · rfl
      next u =>
        apply b
        have eq : bank (extraIdx p (Nat.le_of_not_gt u))=p := by
          apply Fin.ext
          change 9+(p.val-9)=p.val
          omega
        rwa [eq]

variable (A : TM j)
abbrev Work (j : ℕ) := Fin (9+j) → Tape

def join (c : Cfg j A.Q) (w : Work j) : Cfg (9+j) (play A).Q :=
  ⟨.inl c.state,c.input,w,c.output⟩

def nextWork (w : Work j) (v : Fin j → Γw) (d : Fin j → Dir3) : Work j :=
  fun p => (w p).writeAndMove (writes (fun k => (w k).read) v p).toΓ (moves d p)

theorem next_bank (w : Work j) (v : Fin j → Γw) (d : Fin j → Dir3) (r : Fin j) :
    nextWork w v d (bank r)=(w (bank r)).writeAndMove (v r).toΓ (d r) := by
  simp only [nextWork,writes,moves,dite_eq_right (bank_ge r),bank_extra]

variable {g m t : ℕ} {w : Work j} {c f : Cfg j A.Q}

theorem follow (r : A.reachesIn t c f) (clock : w (fuel j)=meter g m)
    (data : ∀ i, w (bank i)=c.work i) :
    ∃ v, (play A).reachesIn t (join A c w) (join A f v) ∧ v (fuel j)=meter g (m+t) := by
  induction r generalizing m w with
  | zero => exact ⟨_,.zero,clock⟩
  | @step c z n f h _ ih =>
    have go := A.state_ne_qhalt_of_step h
    rw [TM.step,ite_eq_right go] at h
    obtain rfl := (Option.some.inj h).symm
    let a := A.δ c.state c.input.read (fun i => (c.work i).read) c.output.read
    let u := nextWork w a.2.1 a.2.2.2.2.1
    have advance : u (fuel j)=meter g (m+1) := by
      change (w (fuel j)).writeAndMove (readBackWrite (w (fuel j)).read).toΓ .right=_
      rw [clock,meter_step]
    have next (i : Fin j) : u (bank i)=(c.work i).writeAndMove (a.2.1 i).toΓ (a.2.2.2.2.1 i) := by
      rw [show u=nextWork w a.2.1 a.2.2.2.2.1 from rfl,next_bank,data]
    obtain ⟨v,path,last⟩ := ih advance next
    refine ⟨v,.step ?_ path,by rw [last,show m+1+n=m+(n+1) by omega]⟩
    have eq : (fun i => (w (bank i)).read)=(fun i => (c.work i).read) :=
      funext fun i => by rw [data]
    simp only [TM.step,play,join,ite_eq_right Sum.inl_ne_inr,ite_eq_right go,eq]
    rfl

end
end CoastlineQ.Own.Pace
#print axioms CoastlineQ.Own.Pace.follow
