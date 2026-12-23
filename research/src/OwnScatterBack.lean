import OwnMacro
import OwnPredictScatter
import Complexitylib.Models.TuringMachine.SingleTape.Internal.Correctness

/-! The leftward sweep never revisits a cell it has written. Each
original head bit pays for a possible clear and one later deposit.
The proof tracks the number of pending deposits and the remaining
set of original head-bit locations, independently of the scan length. -/
namespace CoastlineQ.Own.ScatterBack
open Complexity Complexity.TM Complexity.NTM.SingleTape
open Macro (Physical atStep faults)
open scoped Classical
noncomputable section

variable {k : ℕ} {N : NTM k}

private def debit (N : NTM k) (z : Physical N) : ℕ :=
  if ¬Motion.calm (Predict.predictor N) z then 1 else 0

private theorem sum_debits (N : NTM k) (z : Physical N) (n : ℕ) :
    faults N z n = ∑ j ∈ Finset.range n, debit N (atStep N z j) := by
  simp only [faults,debit,Finset.sum_boole,Nat.cast_id]

private theorem first (N : NTM k) (z : Physical N) (n : ℕ) :
    faults N z (n+1) = faults N (atStep N z 1) n + debit N z := by
  rw [sum_debits,Finset.sum_range_succ',sum_debits]
  have shift (i : ℕ) : atStep N z (i+1) = atStep N (atStep N z 1) i := by
    rw [Nat.add_comm]
    exact (NTM.singleTapeSim N).trace_add_fun 1 i (fun _ => false) z
  refine congrArg (· + debit N z) ?_
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (debit N) (shift i)

private def pending (lc : Fin k → Bool) := Finset.univ.filter fun j => lc j=true

private theorem raise (lc : Fin k → Bool) (j : Fin k) :
    (pending (Function.update lc j true)).card ≤ (pending lc).card+1 := by
  apply le_trans _ (Finset.card_insert_le j (pending lc))
  apply Finset.card_le_card
  intro i hi
  by_cases e : i=j
  · exact Finset.mem_insert.mpr (.inl e)
  have on := (Finset.mem_filter.mp hi).2
  rw [Function.update_of_ne e] at on
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩)

private theorem lower (lc : Fin k → Bool) (j : Fin k) (on : lc j=true) :
    (pending (Function.update lc j false)).card+1 ≤ (pending lc).card := by
  have sub : pending (Function.update lc j false) ⊆ (pending lc).erase j := by
    intro i hi
    have bit := (Finset.mem_filter.mp hi).2
    by_cases e : i=j
    · subst i
      simp at bit
    rw [Function.update_of_ne e] at bit
    exact Finset.mem_erase.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bit⟩⟩
  have yes : j ∈ pending lc := Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩
  exact (Nat.succ_le_succ (Finset.card_le_card sub)).trans_eq (Finset.card_erase_add_one yes)

private theorem io {z : Physical N} {d : Scatter2Data k N.Q} (st : z.state=SimQ.scatter2 d)
    (hi : z.input.read≠Γ.start) (ho : z.output.read≠Γ.start) :
    (atStep N z 1).input=z.input ∧ (atStep N z 1).output=z.output := by
  obtain ⟨q,g,d,a,b,p,lm,lc⟩ := d
  unfold atStep
  rw [scatter2_trace1 N _ false z st]
  change z.input.move (idleDir z.input.read)=z.input ∧
    z.output.writeAndMove (readBackWrite z.output.read).toΓ (idleDir z.output.read)=z.output
  constructor
  · simp [idleDir,hi,Tape.move]
  · rw [TM.toΓ_readBackWrite_of_ne_start ho]
    simp only [idleDir,ho,↓reduceIte]
    change (z.output.write z.output.read).move Dir3.stay = z.output
    unfold Tape.write Tape.read
    split <;> simp [Tape.move,Function.update_eq_self]

/-- A clear creates at most one pending deposit, a deposit consumes one.
At the other positions the predictor certifies the full physical action. -/
private theorem payment (N : NTM k) (q : N.Q) (g : Γw × Dir3) (d : Dir3) (a b : Γ)
    (p : SweepPos k) (lm lc : Fin k → Bool) (z : Physical N) (S : Finset ℕ) (n : ℕ)
    (st : z.state=SimQ.scatter2 (q,g,d,a,b,p,lm,lc))
    (hi : z.input.read≠Γ.start) (hw : (z.work 0).read≠Γ.start) (ho : z.output.read≠Γ.start)
    (marked : p.2=0 → (z.work 0).read=Γ.one → n∈S) :
    ∃ lm' lc', (atStep N z 1).state=SimQ.scatter2 (q,g,d,a,b,retreatSweep k p,lm',lc') ∧
      2*(S.erase n).card + (pending lc').card + debit N z ≤ 2*S.card + (pending lc).card := by
  have state : (atStep N z 1).state =
      (scatter2Step (q,g,d,a,b,p,lm,lc) z.input.read (z.work 0).read z.output.read).1 := by
    unfold atStep
    rw [scatter2_trace1 N _ false z st]
  have cost : debit N z ≤ 1 := by unfold debit;split <;> decide
  have weak : (S.erase n).card ≤ S.card := Finset.card_erase_le
  have free (head : p.2=0 → ∀ h : p.1.val<k, ¬((z.work 0).read=Γ.one ∧ lm ⟨p.1.val,h⟩=true))
      (carry : p.2=0 → ∀ h : p.1.val<k, lc ⟨p.1.val,h⟩=false) : debit N z = 0 := by
    have calm : Motion.calm (Predict.predictor N) z := by
      unfold Motion.calm
      rw [st]
      exact Predict.scatter2_general N hi hw ho head carry
    rw [debit,ite_eq_right (not_not.mpr calm)]
  by_cases slot : p.2=0
  · by_cases real : p.1.val<k
    · let j : Fin k := ⟨p.1.val,real⟩
      by_cases hit : (z.work 0).read=Γ.one ∧ lm ⟨p.1.val,real⟩=true
      · have paid := Finset.card_erase_add_one (marked slot hit.1)
        have inc := raise lc j
        refine ⟨lm,Function.update lc j true,?_,by omega⟩
        rw [state]
        simp only [j,scatter2Step,ite_eq_right hw,ite_eq_left slot,dite_eq_left real,ite_eq_left hit]
      by_cases on : lc ⟨p.1.val,real⟩=true
      · have dec := lower lc j on
        refine ⟨Function.update lm j false,Function.update lc j false,?_,by omega⟩
        rw [state]
        simp only [j,scatter2Step,ite_eq_right hw,ite_eq_left slot,dite_eq_left real,
          ite_eq_right hit,ite_eq_left on]
      have zero := free (fun _ _ => hit) (fun _ _ => Bool.eq_false_iff.mpr on)
      refine ⟨lm,lc,?_,by omega⟩
      rw [state]
      simp only [scatter2Step,ite_eq_right hw,ite_eq_left slot,dite_eq_left real,
        ite_eq_right hit,ite_eq_right on]
    have zero := free (fun _ h => (real h).elim) (fun _ h => (real h).elim)
    refine ⟨lm,lc,?_,by omega⟩
    rw [state]
    simp only [scatter2Step,ite_eq_right hw,ite_eq_left slot,dite_eq_right real]
  have zero := free (fun e => (slot e).elim) (fun e => (slot e).elim)
  refine ⟨lm,lc,?_,by omega⟩
  rw [state]
  simp only [scatter2Step,ite_eq_right hw,ite_eq_right slot]

private theorem retreat (p : SweepPos k) {n : ℕ} (pos : p.2.val=n%3) (ne : n≠0) :
    (retreatSweep k p).2.val = (n-1)%3 := by
  obtain ⟨j,s⟩ := p
  fin_cases s
  · change 0=n%3 at pos
    change 2=(n-1)%3
    omega
  · change 1=n%3 at pos
    change 0=(n-1)%3
    omega
  · change 2=n%3 at pos
    change 1=(n-1)%3
    omega

private def Unread (w : Tape) (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ n → w.cells i≠Γ.start ∧ ((i-1)%3=0 → w.cells i=Γ.one → i∈S)

private theorem scan (N : NTM k) (q : N.Q) (g : Γw × Dir3) (d : Dir3) (a b : Γ)
    (n : ℕ) (p : SweepPos k) (lm lc : Fin k → Bool) (z : Physical N) (S : Finset ℕ)
    (st : z.state=SimQ.scatter2 (q,g,d,a,b,p,lm,lc)) (head : (z.work 0).head=n)
    (pos : n≠0 → p.2.val=(n-1)%3) (unread : Unread (z.work 0) n S)
    (hi : z.input.read≠Γ.start) (ho : z.output.read≠Γ.start) :
    faults N z (n+1) ≤ 2*S.card + (pending lc).card + 1 := by
  induction n generalizing p lm lc z S with
  | zero => exact Macro.bound.trans (by omega)
  | succ n ih =>
    obtain ⟨no,mark⟩ := unread (n+1) (by omega) le_rfl
    have slot : p.2.val=n%3 := pos (Nat.succ_ne_zero _)
    have hw : (z.work 0).read≠Γ.start := by rw [Tape.read,head];exact no
    have found (atZero : p.2=0) (one : (z.work 0).read=Γ.one) : n+1 ∈ S := by
      rw [Tape.read,head] at one
      exact mark (by rw [Nat.add_sub_cancel,←slot,atZero];rfl) one
    obtain ⟨lm',lc',state,fee⟩ := payment N q g d a b p lm lc z S (n+1) st hi hw ho found
    obtain ⟨_,_,back,cells⟩ :=
      scatter2_step_stays N false _ z st (by omega) (by rw [head];exact no)
    obtain ⟨inEq,outEq⟩ := io (N:=N) st hi ho
    have here : ((atStep N z 1).work 0).head=n := back.trans (by rw [head,Nat.add_sub_cancel])
    have next : Unread ((atStep N z 1).work 0) n (S.erase (n+1)) := by
      intro i low le
      have eq : ((atStep N z 1).work 0).cells i = (z.work 0).cells i := cells i (by omega)
      rw [eq]
      obtain ⟨clean,present⟩ := unread i low (by omega)
      exact ⟨clean,fun s v => Finset.mem_erase.mpr ⟨by omega,present s v⟩⟩
    have rest := ih (retreatSweep k p) lm' lc' (atStep N z 1) (S.erase (n+1))
      state here (retreat p slot) next (by rw [inEq];exact hi) (by rw [outEq];exact ho)
    rw [first]
    omega

/-- Exactly one possible marker location per simulated tape. A head
at zero need not have a positive marker, which only lowers the cost. -/
private def markers (w : Fin k → Tape) :=
  (Finset.univ : Finset (Fin k)).image fun j => headBitCell k (w j).head j

private theorem initial {M : ℕ} {t : Tape} {w : Fin k → Tape} (hk : 1≤k)
    (inv : SimInvAt k t w M) : Unread t (3*k*M) (markers w) := by
  intro i pos le
  have endAt : blockStart k (M+1) = 1+3*k*M := by
    simp only [blockStart,blockWidth,Nat.add_sub_cancel]
    rw [Nat.mul_comm M (3*k)]
  refine ⟨inv.materialized_ne_start pos (by omega),?_⟩
  intro slot one
  have small : (i-1)/3 < k*M :=
    Nat.div_lt_of_lt_mul (by rw [←Nat.mul_assoc];omega)
  obtain ⟨b,j,hb,hj,place⟩ : ∃ b j, b<M ∧ j<k ∧ k*b+j=(i-1)/3 :=
    ⟨(i-1)/3/k,(i-1)/3%k,Nat.div_lt_of_lt_mul small,Nat.mod_lt _ hk,Nat.div_add_mod _ _⟩
  let r : Fin k := ⟨j,hj⟩
  have addr : i = headBitCell k (b+1) r := by
    simp only [headBitCell,blockStart,blockWidth,Nat.add_sub_cancel,r]
    rw [Nat.mul_comm b (3*k),Nat.mul_assoc]
    omega
  rw [addr,inv.headBit _ (Nat.succ_pos b) hb r] at one
  split at one
  · rename_i yes
    exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,by rw [yes,←addr]⟩
  contradiction

theorem encoded (N : NTM k) (M : ℕ) (hk : 1≤k) (w : Fin k → Tape)
    (q : N.Q) (g : Γw × Dir3) (d : Dir3) (a b : Γ) (lm : Fin k → Bool) (z : Physical N)
    (st : z.state=SimQ.scatter2 (q,g,d,a,b,(⟨k-1,by omega⟩,2),lm,fun _ => false))
    (head : (z.work 0).head=blockStart k (M+1)-1)
    (inv : SimInvAt k (z.work 0) w M)
    (hi : z.input.read≠Γ.start) (ho : z.output.read≠Γ.start) :
    faults N z (3*k*M+1) ≤ 2*k+1 := by
  have start : (z.work 0).head=3*k*M := by
    rw [head,blockStart,blockWidth,Nat.add_sub_cancel,Nat.mul_comm M (3*k)]
    omega
  have pos : 3*k*M≠0 → 2=(3*k*M-1)%3 := by
    rw [Nat.mul_assoc]
    omega
  have bound := scan N q g d a b (3*k*M) (⟨k-1,by omega⟩,2) lm (fun _ => false) z
    (markers w) st start pos (initial hk inv) hi ho
  have size : (markers w).card ≤ k := by
    apply Finset.card_image_le.trans
    simp
  have empty : (pending (fun _ : Fin k => false)).card=0 := by simp [pending]
  omega

set_option linter.unusedVariables false in
theorem linear (N : NTM k) (c : Cfg k N.Q) (M : ℕ) (hk : 1≤k)
    (q' : N.Q) (oWoD : Γw × Dir3) (iD : Dir3) (iSym oSym : Γ) (wact : Fin k → Γw × Dir3)
    (c1 : Cfg 1 (SimQ k N.Q))
    (hst : c1.state = SimQ.scatter2 (q', oWoD, iD, iSym, oSym, (⟨k - 1, by omega⟩, 2),
        (fun t => decide ((wact t).2 = Dir3.left)), (fun _ => false)))
    (hhead : (c1.work 0).head = blockStart k (M + 2) - 1)
    (hinv : SimInvAt k (c1.work 0) (fun t => scatterInterWork (c.work t) (wact t)) (M + 1))
    (hwf0 : ∀ j : Fin k, (c.work j).cells 0 = Γ.start)
    (hns0 : ∀ (j : Fin k) (p : ℕ), 1 ≤ p → (c.work j).cells p ≠ Γ.start)
    (hle : ∀ j : Fin k, (c.work j).head ≤ M)
    (his : c1.input.read ≠ Γ.start) (hos : c1.output.read ≠ Γ.start) :
    faults N c1 (3*k*(M+1)+1) ≤ 2*k+1 :=
  encoded N (M+1) hk _ q' oWoD iD iSym oSym _ c1 hst hhead hinv his hos

theorem sweep (N : NTM k) (c : Cfg k N.Q) (M : ℕ) (hk : 1≤k)
    (q' : N.Q) (oWoD : Γw × Dir3) (iD : Dir3) (iSym oSym : Γ) (wact : Fin k → Γw × Dir3)
    (c1 : Cfg 1 (SimQ k N.Q))
    (hst : c1.state = SimQ.scatter2 (q', oWoD, iD, iSym, oSym, (⟨k - 1, by omega⟩, 2),
        (fun t => decide ((wact t).2 = Dir3.left)), (fun _ => false)))
    (hhead : (c1.work 0).head = blockStart k (M + 2) - 1)
    (hinv : SimInvAt k (c1.work 0) (fun t => scatterInterWork (c.work t) (wact t)) (M + 1))
    (hwf0 : ∀ j : Fin k, (c.work j).cells 0 = Γ.start)
    (hns0 : ∀ (j : Fin k) (p : ℕ), 1 ≤ p → (c.work j).cells p ≠ Γ.start)
    (hle : ∀ j : Fin k, (c.work j).head ≤ M)
    (his : c1.input.read ≠ Γ.start) (hos : c1.output.read ≠ Γ.start) :
    faults N c1 (3*k*(M+1)+1) ≤ 100*(k+1)^2 := by
  apply (linear N c M hk q' oWoD iD iSym oSym wact c1 hst hhead hinv hwf0 hns0 hle his hos).trans
  nlinarith

end
end CoastlineQ.Own.ScatterBack
#print axioms CoastlineQ.Own.ScatterBack.encoded
#print axioms CoastlineQ.Own.ScatterBack.linear
#print axioms CoastlineQ.Own.ScatterBack.sweep
