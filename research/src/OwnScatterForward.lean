import OwnScatterForwardSlot

/-! The possible exceptions on the old region occupy at most two
triples per simulated tape.  We charge the entire last new block and
turnaround.  This bound is independent of the number of old blocks. -/
namespace CoastlineQ.Own.ScatterForward
open Complexity Complexity.TM Complexity.NTM.SingleTape
open Macro
open scoped Classical
noncomputable section

variable {k : ℕ}

private theorem encoded (s : Γ) :
    ((encSymΓ s).1=Γ.zero ∨ (encSymΓ s).1=Γ.one) ∧
    ((encSymΓ s).2=Γ.zero ∨ (encSymΓ s).2=Γ.one) := by
  cases s <;> decide

/-- All three old cells are preserved away from the head and from
a possible deposit immediately to its right. -/
theorem Slot.quiet {N : NTM k} {c : Cfg k N.Q} {M b : ℕ} {j : Fin k}
    {wact : Fin k → Γw × Dir3} {z : Physical N} (h : Slot N c M b wact j z)
    (away : (c.work j).head≠b) (prev : (c.work j).head≠b-1) (r : Fin 3) :
    Motion.calm (Predict.predictor N) (atStep N z r.val) := by
  obtain ⟨q,g,d,i,o,rc,lm,st,keep⟩ := h.state
  have carryOff : rc j=false := (keep _ le_rfl).trans (decide_eq_false (fun e => prev e.1))
  obtain ⟨old,h1,h2⟩ := h.inv.oldTape j le_rfl
  have zero : (z.work 0).read=Γ.zero := by
    rw [Tape.read,h.head,old,ite_eq_right away]
  have bits := encoded ((c.work j).cells b)
  have high : (z.work 0).cells ((z.work 0).head+1)=Γ.zero ∨
      (z.work 0).cells ((z.work 0).head+1)=Γ.one := by
    rw [h.head]
    change (z.work 0).cells (symCell k b j)=Γ.zero ∨ (z.work 0).cells (symCell k b j)=Γ.one
    rw [h1]
    exact bits.1
  have low : (z.work 0).cells ((z.work 0).head+2)=Γ.zero ∨
      (z.work 0).cells ((z.work 0).head+2)=Γ.one := by
    rw [h.head]
    change (z.work 0).cells (symCell k b j+1)=Γ.zero ∨ (z.work 0).cells (symCell k b j+1)=Γ.one
    rw [h2]
    exact bits.2
  have a := scatter1_nohead_slot0 N false q wact g d i o j.val j.isLt rc lm false z
    st zero carryOff h.input h.output
  have b1 := scatter1_nohead_sym N false q wact g d i o j.castSucc 1 (by decide) rc lm false
    ((NTM.singleTapeSim N).trace 1 (fun _ => false) z)
    (by rw [a]; rfl) (by rw [a]; exact (Predict.binary high).2)
    (by rw [a]; exact (Predict.binary high).1) (by rw [a]; exact h.input) (by rw [a]; exact h.output)
  fin_cases r
  · change Motion.calm (Predict.predictor N) z
    unfold Motion.calm
    rw [st]
    exact Predict.scatter1 N h.input (Or.inl zero) h.output (fun _ => zero ▸ (by decide))
      rfl (fun _ _ => carryOff)
  · change Motion.calm (Predict.predictor N) ((NTM.singleTapeSim N).trace 1 (fun _ => false) z)
    rw [a]
    exact Predict.scatter1 N h.input high h.output (fun e => ((by decide : (1:Fin 3)≠0) e).elim)
      rfl (fun e => ((by decide : (1:Fin 3)≠0) e).elim)
  · change Motion.calm (Predict.predictor N) (atStep N z (1+1))
    rw [plus]
    unfold atStep
    rw [b1,a]
    exact Predict.scatter1 N h.input low h.output (fun e => ((by decide : (2:Fin 3)≠0) e).elim)
      rfl (fun e => ((by decide : (2:Fin 3)≠0) e).elim)

def triples (f : Fin k → ℕ) :=
  (Finset.univ : Finset (Fin k × Fin 3)).image (fun u => 3*k*f u.1 + 3*u.1.val + u.2.val)

theorem size (f : Fin k → ℕ) : (triples f).card≤3*k := by
  apply le_trans Finset.card_image_le
  simp [Nat.mul_comm]

theorem locations (N : NTM k) (c : Cfg k N.Q) (M : ℕ) (z : Physical N) (hk : 1≤k)
    (quiet : ∀ B, B<M → ∀ j : Fin k, (c.work j).head≠B+1 → (c.work j).head≠B →
      ∀ r : Fin 3, Motion.calm (Predict.predictor N) (atStep N z (3*k*B+3*j.val+r.val))) :
    faults N z (3*k*(M+1)+1)≤9*k+1 := by
  let old := triples (fun j : Fin k => (c.work j).head-1)
  let land := triples (fun j : Fin k => (c.work j).head)
  let fresh := (Finset.range (3*k+1)).image (fun i => 3*k*M+i)
  apply Macro.count (old ∪ land ∪ fresh)
  · have last : fresh.card≤3*k+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
    have orig : old.card≤3*k := size _
    have dep : land.card≤3*k := size _
    have a := Finset.card_union_le old land
    have b := Finset.card_union_le (old ∪ land) fresh
    omega
  intro s bound outside
  have l : s<3*k*M := by
    by_contra! e
    rw [Nat.mul_succ] at bound
    apply outside
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨s-3*k*M,Finset.mem_range.mpr (by omega),by omega⟩)
  obtain ⟨B,t,lB,lt,split⟩ : ∃ B t, B<M ∧ t<3*k ∧ 3*k*B+t=s :=
    ⟨s/(3*k),s%(3*k),Nat.div_lt_of_lt_mul l,Nat.mod_lt _ (by omega),Nat.div_add_mod _ _⟩
  obtain ⟨m,n,lm,ln,place⟩ : ∃ m n, m<k ∧ n<3 ∧ 3*m+n=t :=
    ⟨t/3,t%3,Nat.div_lt_of_lt_mul lt,Nat.mod_lt _ (by decide),Nat.div_add_mod _ _⟩
  let j : Fin k := ⟨m,lm⟩
  let r : Fin 3 := ⟨n,ln⟩
  have eq : 3*k*B+3*j.val+r.val=s := by rw [Nat.add_assoc,place,split]
  have a : (c.work j).head≠B+1 := by
    intro e
    apply outside
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(j,r),Finset.mem_univ _,?_⟩))
    change 3*k*((c.work j).head-1)+3*j.val+r.val=s
    rw [e,Nat.add_sub_cancel]
    exact eq
  have u : (c.work j).head≠B := by
    intro e
    apply outside
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(j,r),Finset.mem_univ _,?_⟩))
    change 3*k*(c.work j).head+3*j.val+r.val=s
    rw [e]
    exact eq
  rw [←eq]
  exact quiet B lB j a u r

section Sweep

variable (N : NTM k) (c : Cfg k N.Q) (M : ℕ) (q' : N.Q)
    (wact : Fin k → Γw × Dir3) (oWoD : Γw × Dir3) (iD : Dir3) (iSym oSym : Γ)
    (c1 : Physical N)
    (hst : c1.state=SimQ.scatter1 (q',wact,oWoD,iD,iSym,oSym,(0,0),
        (fun j => decide ((c.work j).read=Γ.start)),(fun _ => false),false,false))
    (hhead : (c1.work 0).head=blockStart k 1)
    (hinv : SimInvAt k (c1.work 0) c.work M) (hk : 1≤k)
    (hr0 : ∀ j : Fin k, (c.work j).head=0 → (wact j).2=Dir3.right)
    (his : c1.input.read≠Γ.start) (hos : c1.output.read≠Γ.start)
include hst hhead hinv hk hr0 his hos

theorem linear : faults N c1 (3*k*(M+1)+1)≤9*k+1 := by
  have rc : (fun j => decide ((c.work j).read=Γ.start))=carry (N:=N) c wact 1 := by
    funext j
    rw [carry,decide_eq_decide,Tape.read]
    constructor
    · intro e
      have h : (c.work j).head=0 := by
        by_contra ne
        exact hinv.noStart j _ (by omega) e
      exact ⟨h,hr0 j h⟩
    rintro ⟨e,_⟩
    rw [e]
    exact hinv.wfStart j
  have init : Boundary N c M 1 wact c1 :=
    ⟨⟨q',oWoD,iD,iSym,oSym,fun _ => false,by rw [hst,rc]⟩,hhead,
      scatter1MidInv_init wact hinv,his,hos⟩
  apply locations N c M c1 hk
  intro B l j a u r
  rw [plus,plus]
  exact ((init.blocks B l.le).slot (Nat.succ_pos _) l j.val j.isLt).quiet a u r

omit his hos in
/-- Same hypotheses as scatter1_sweep with the false choice fixed.
The beyond-region blank-cell premise is only needed by the library
for the resulting tape invariant. The count already bills that block. -/
theorem sweep (_hwb : ∀ (j : Fin k) (p : ℕ), M<p → (c.work j).cells p=Γ.blank)
    (hi : c1.input.read≠Γ.start) (ho : c1.output.read≠Γ.start) :
    faults N c1 (3*k*(M+1)+1)≤100*(k+1)^2 := by
  have l := linear N c M q' wact oWoD iD iSym oSym c1 hst hhead hinv hk hr0 hi ho
  exact l.trans (by nlinarith)

end Sweep
end
end CoastlineQ.Own.ScatterForward
#print axioms CoastlineQ.Own.ScatterForward.Slot.quiet
#print axioms CoastlineQ.Own.ScatterForward.linear
#print axioms CoastlineQ.Own.ScatterForward.sweep
