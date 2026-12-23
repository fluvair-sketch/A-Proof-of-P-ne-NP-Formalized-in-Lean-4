import OwnMacro
import OwnPredictScatter

/-! Block and triple entry states for the physical forward scatter.
Only the carries of tapes still ahead of the scan are needed. -/
namespace CoastlineQ.Own.ScatterForward
open Complexity Complexity.TM Complexity.NTM.SingleTape
open Macro
open scoped Classical
noncomputable section

variable {k : ℕ} {N : NTM k} {c : Cfg k N.Q} {M b : ℕ}
    {wact : Fin k → Γw × Dir3} {z : Physical N}

theorem plus (N : NTM k) (z : Physical N) (a b : ℕ) :
    atStep N z (a+b)=atStep N (atStep N z a) b :=
  (NTM.singleTapeSim N).trace_add_fun a b (fun _ => false) z

def carry (c : Cfg k N.Q) (wact : Fin k → Γw × Dir3) (b : ℕ) (j : Fin k) :=
  decide ((c.work j).head=b-1 ∧ (wact j).2=Dir3.right)

structure Boundary (N : NTM k) (c : Cfg k N.Q) (M b : ℕ)
    (wact : Fin k → Γw × Dir3) (z : Physical N) : Prop where
  state : ∃ q g d i o lm, z.state=SimQ.scatter1
    (q,wact,g,d,i,o,(0,0),carry (N:=N) c wact b,lm,false,false)
  head : (z.work 0).head=blockStart k b
  mid : Scatter1MidInv (z.work 0) c.work wact M b
  input : z.input.read≠Γ.start
  output : z.output.read≠Γ.start

theorem Boundary.advance (h : Boundary N c M b wact z) (lo : 1≤b) (hi : b≤M) :
    Boundary N c M (b+1) wact (atStep N z (3*k)) := by
  obtain ⟨q,g,d,i,o,lm,st⟩ := h.state
  obtain ⟨t,run,hd,md⟩ := scatter1_block_step N false c b M lo hi q wact g d i o
    (carry (N:=N) c wact b) lm (fun _ => rfl) z st h.head h.mid h.input h.output
  unfold atStep
  rw [run]
  exact ⟨⟨q,g,d,i,o,_,rfl⟩,hd,md,h.input,h.output⟩

theorem Boundary.blocks (h : Boundary N c M 1 wact z) (B : ℕ) (l : B≤M) :
    Boundary N c M (B+1) wact (atStep N z (3*k*B)) := by
  induction B with
  | zero => rw [Nat.mul_zero]; exact h
  | succ B ih =>
    rw [Nat.mul_succ,plus]
    exact (ih (by omega)).advance (by omega) l

structure Slot (N : NTM k) (c : Cfg k N.Q) (M b : ℕ)
    (wact : Fin k → Γw × Dir3) (j : Fin k) (z : Physical N) : Prop where
  state : ∃ q g d i o rc lm, z.state=SimQ.scatter1
      (q,wact,g,d,i,o,(j.castSucc,0),rc,lm,false,false) ∧
    ∀ r : Fin k, j.val≤r.val → rc r=carry (N:=N) c wact b r
  head : (z.work 0).head=headBitCell k b j
  inv : Scatter1BlockInv (z.work 0) c.work wact M b j.val
  input : z.input.read≠Γ.start
  output : z.output.read≠Γ.start

/-- The five library triple lemmas already account for the physical
writes.  A triple can change only its own right-carry slot. -/
theorem Slot.next {m : ℕ} {hm : m<k} (h : Slot N c M b wact ⟨m,hm⟩ z)
    (lo : 1≤b) (hi : b≤M) (more : m+1<k) :
    Slot N c M b wact ⟨m+1,more⟩ (atStep N z 3) := by
  obtain ⟨q,g,d,i,o,rc,lm,st,keep⟩ := h.state
  let j : Fin k := ⟨m,hm⟩
  have old : rc j=decide ((c.work j).head=b-1 ∧ (wact j).2=Dir3.right) := keep j le_rfl
  have next (t : Tape) (rc' lm' : Fin k → Bool)
      (run : atStep N z 3=⟨SimQ.scatter1 (q,wact,g,d,i,o,
        (⟨if m+1<k then m+1 else 0,by split <;> omega⟩,0),rc',lm',false,false),
          z.input,fun _ => t,z.output⟩)
      (hd : t.head=headBitCell k b j+3)
      (inv : Scatter1BlockInv t c.work wact M b (m+1))
      (rest : ∀ r, r≠j → rc' r=rc r) :
      Slot N c M b wact ⟨m+1,more⟩ (atStep N z 3) := by
    rw [run]
    refine ⟨⟨q,g,d,i,o,rc',lm',?_,?_⟩,?_,inv,h.input,h.output⟩
    · simp only [ite_eq_left more]
      rfl
    · intro r lr
      have ne : r≠j := by
        intro e
        subst r
        change m+1≤m at lr
        omega
      exact (rest _ ne).trans (keep _ (by change m+1≤r.val at lr; exact Nat.le_of_succ_le lr))
    · change t.head=blockStart k b+3*(m+1)
      rw [hd]
      simp only [j,headBitCell]
      omega
  by_cases head : (c.work j).head=b
  · cases dir : (wact j).2 with
    | left =>
      obtain ⟨t,r,a,v⟩ := scatter1_tape_head_left N false c b M lo hi m hm q wact g d i o
        rc lm z st h.head h.inv head dir h.input h.output
      exact next _ _ _ r a v (fun _ _ => rfl)
    | stay =>
      obtain ⟨t,r,a,v⟩ := scatter1_tape_head_stay N false c b M lo hi m hm q wact g d i o
        rc lm z st h.head h.inv head dir h.input h.output
      exact next _ _ _ r a v (fun _ _ => rfl)
    | right =>
      obtain ⟨t,r,a,v⟩ := scatter1_tape_head_right N false c b M lo hi m hm q wact g d i o
        rc lm z st h.head h.inv head dir h.input h.output
      exact next _ _ _ r a v (fun _ ne => Function.update_of_ne ne _ _)
  by_cases dep : (c.work j).head=b-1 ∧ (wact j).2=Dir3.right
  · obtain ⟨t,r,a,v⟩ := scatter1_tape_deposit N false c b M lo hi m hm q wact g d i o
      rc lm z st h.head h.inv dep (old.trans (decide_eq_true dep)) h.input h.output
    exact next _ _ _ r a v (fun _ ne => Function.update_of_ne ne _ _)
  obtain ⟨t,r,a,v⟩ := scatter1_tape_nohead N false c b M lo hi m hm q wact g d i o
    rc lm z st h.head h.inv head dep old h.input h.output
  exact next _ _ _ r a v (fun _ _ => rfl)

theorem Boundary.slot (h : Boundary N c M b wact z) (lo : 1≤b) (hi : b≤M)
    (m : ℕ) (hm : m<k) : Slot N c M b wact ⟨m,hm⟩ (atStep N z (3*m)) := by
  induction m with
  | zero =>
    obtain ⟨q,g,d,i,o,lm,s⟩ := h.state
    exact ⟨⟨q,g,d,i,o,_,lm,s,fun _ _ => rfl⟩,h.head,Scatter1BlockInv.ofMid hi h.mid,h.input,h.output⟩
  | succ m ih =>
    rw [Nat.mul_succ,plus]
    exact (ih (by omega)).next lo hi hm

end
end CoastlineQ.Own.ScatterForward
#print axioms CoastlineQ.Own.ScatterForward.Boundary.blocks
#print axioms CoastlineQ.Own.ScatterForward.Boundary.slot
