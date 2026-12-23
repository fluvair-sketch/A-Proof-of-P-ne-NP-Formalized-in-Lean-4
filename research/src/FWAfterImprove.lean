import FWAfterTypes

/-! Uniform selection under collapse. The bounded quantifiers for
    a lost row and a competing candidate use the actual request size.
    Both tests retain the native width and the original page budget.
    This module does not assume the existence of a qualifying repair. -/
namespace FinalWeave.AfterImprove
open Complexity BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next Coast.Native
open Feedback.Native (demand)
open scoped Classical
noncomputable section

variable {X C D E : Bits → Bits}

theorem input_fp (a : X∈FP) (b : C∈FP) (d : D∈FP) (e : E∈FP) :
    (fun t => input (X t) (C t) (D t) (E t))∈FP :=
  mem_FP_pair (mem_FP_pair (mem_FP_pair a b) d) e

private theorem input_size (p c d r : Bits) : p.length≤(input p c d r).length := by
  simp only [input,pair_length]
  omega

private theorem demand_fp (a : X∈FP) (b : C∈FP) (d : D∈FP) :
    FPPred (fun z => demand (X z) (C z) (D z)) := by
  obtain ⟨_,h⟩ := Shore.contract
  have test : FPPred (fun z => z∈Shore.body) := exists_decisionFn_of_mem_P h.cheap
  exact test.comp (mem_FP_pair (mem_FP_pair a b) d)

/- A counterexample j to shared p c d e. -/
private def lost : Language :=
  {z | let v := pairFst z
       let p := pairFst (pairFst (pairFst v))
       let c := pairSnd (pairFst (pairFst v))
       let d := pairSnd (pairFst v)
       let e := pairSnd v
       let j := pairSnd z
       j.length=Shore.width p ∧ demand p c j ∧ demand p d j ∧ ¬demand p e j}

private theorem lost_P : lost∈P := by
  have t := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have pc := mem_FP_comp t pairFst_mem_FP
  have p := mem_FP_comp pc pairFst_mem_FP
  have c := mem_FP_comp pc pairSnd_mem_FP
  have d := mem_FP_comp t pairSnd_mem_FP
  have e := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have size := FPPred.eq UnaryFn.index ((uniformCompactRowLength_unary 2).comp p)
  exact (size.and ((demand_fp p c pairSnd_mem_FP).and
    ((demand_fp p d pairSnd_mem_FP).and (demand_fp p e pairSnd_mem_FP).not))).mem_P

private theorem shared_iff {q : Polynomial ℕ} (bound : ∀ p, Shore.width p≤q.eval p.length)
    (p c d e : Bits) : input p c d e ∉ polyExistsLang q lost ↔ shared p c d e := by
  simp only [mem_polyExistsLang,lost,input,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · intro clear j len hc hd
    have fit := (bound p).trans (polynomial_eval_mono_nat q (input_size p c d e))
    exact Classical.byContradiction (fun bad => clear ⟨j,len.trans_le fit,len,hc,hd,bad⟩)
  rintro h ⟨j,_,len,hc,hd,bad⟩
  exact bad (h j len hc hd)

theorem shared_fp (eq : Complexity.P=Complexity.NP) (a : X∈FP) (b : C∈FP)
    (d : D∈FP) (e : E∈FP) : FPPred (fun t => shared (X t) (C t) (D t) (E t)) := by
  obtain ⟨q,contract⟩ := Shore.contract
  have fast : polyExistsLang q lost∈P := eq.symm ▸ exists_bound q lost_P
  have test : FPPred (fun z => z∈polyExistsLang q lost) := exists_decisionFn_of_mem_P fast
  exact (test.not.comp (input_fp a b d e)).of_iff
    (fun _ => shared_iff contract.bound _ _ _ _)

/- A strict improvement u on the reference overlap, still passing r. -/
private def better : Language :=
  {z | let v := pairFst z
       let p := pairFst (pairFst (pairFst v))
       let c := pairSnd (pairFst (pairFst v))
       let r := pairSnd (pairFst v)
       let e := pairSnd v
       let u := pairSnd z
       u.length≤p.length^3 ∧ demand p u r ∧ shared p c e u ∧ ¬shared p c u e}

private theorem better_P (eq : Complexity.P=Complexity.NP) : better∈P := by
  have t := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have pc := mem_FP_comp t pairFst_mem_FP
  have p := mem_FP_comp pc pairFst_mem_FP
  have c := mem_FP_comp pc pairSnd_mem_FP
  have r := mem_FP_comp t pairSnd_mem_FP
  have e := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have price := FPPred.le UnaryFn.index ((UnaryFn.length p).pow_const 3)
  exact (price.and ((demand_fp p pairSnd_mem_FP r).and
    ((shared_fp eq p c e pairSnd_mem_FP).and
      (shared_fp eq p c pairSnd_mem_FP e).not))).mem_P

private theorem best_iff (p c r e : Bits) :
    (e.length≤p.length^3 ∧ demand p e r ∧
      input p c r e ∉ polyExistsLang (Polynomial.X^3) better) ↔ best p c r e := by
  simp only [mem_polyExistsLang,Polynomial.eval_pow,Polynomial.eval_X,better,input,
    Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨fee,pass,stop⟩
    refine ⟨fee,pass,fun u low hit hold => ?_⟩
    have fit := low.trans (Nat.pow_le_pow_left (input_size p c r e) 3)
    exact Classical.byContradiction (fun nope => stop ⟨u,fit,low,hit,hold,nope⟩)
  rintro ⟨fee,pass,law⟩
  refine ⟨fee,pass,?_⟩
  rintro ⟨u,_,low,hit,hold,nope⟩
  exact nope (law u low hit hold)

theorem best_fp (eq : Complexity.P=Complexity.NP) (a : X∈FP) (b : C∈FP)
    (r : D∈FP) (e : E∈FP) : FPPred (fun t => best (X t) (C t) (D t) (E t)) := by
  have fast : polyExistsLang (Polynomial.X^3) better∈P :=
    eq.symm ▸ exists_bound _ (better_P eq)
  have test : FPPred (fun z => z∈polyExistsLang (Polynomial.X^3) better) :=
    exists_decisionFn_of_mem_P fast
  have fee := FPPred.le (UnaryFn.length e) ((UnaryFn.length a).pow_const 3)
  exact (fee.and ((demand_fp a e r).and (test.not.comp (input_fp a b r e)))).of_iff
    (fun _ => best_iff _ _ _ _)

def verifies : Language :=
  {z | let v := pairFst z
       let p := pairFst (pairFst (pairFst v))
       let c := pairSnd (pairFst (pairFst v))
       let d := pairSnd (pairFst v)
       let r := pairSnd v
       let e := pairSnd z
       best p c r e ∧ shared p c d e}

theorem verifies_P (eq : Complexity.P=Complexity.NP) : verifies∈P := by
  have t := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have pc := mem_FP_comp t pairFst_mem_FP
  have p := mem_FP_comp pc pairFst_mem_FP
  have c := mem_FP_comp pc pairSnd_mem_FP
  have d := mem_FP_comp t pairSnd_mem_FP
  have r := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  exact ((best_fp eq p c r pairSnd_mem_FP).and (shared_fp eq p c d pairSnd_mem_FP)).mem_P

theorem spec (p c d r e : Bits) :
    pair (input p c d r) e ∈ verifies ↔ best p c r e ∧ shared p c d e := by
  simp only [verifies,input,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

theorem selector (eq : Complexity.P=Complexity.NP) :
    ∃ B∈FP, ∀ p c d r : Bits, (∃ e, best p c r e ∧ shared p c d e) →
      best p c r (B (input p c d r)) ∧ shared p c d (B (input p c d r)) := by
  obtain ⟨B,fp,ok⟩ := ReturnSearch.selector eq (Polynomial.X^3) (verifies_P eq)
  refine ⟨B,fp,fun p c d r hit => (spec p c d r _).mp (ok (input p c d r) ?_).2⟩
  obtain ⟨e,h,pass⟩ := hit
  apply mem_polyExistsLang.mpr
  refine ⟨e,?_,(spec p c d r e).mpr ⟨h,pass⟩⟩
  rw [Polynomial.eval_pow,Polynomial.eval_X]
  exact h.1.trans (Nat.pow_le_pow_left (input_size p c d r) 3)

end
end FinalWeave.AfterImprove
#print axioms FinalWeave.AfterImprove.shared_fp
#print axioms FinalWeave.AfterImprove.best_fp
#print axioms FinalWeave.AfterImprove.verifies_P
#print axioms FinalWeave.AfterImprove.selector
