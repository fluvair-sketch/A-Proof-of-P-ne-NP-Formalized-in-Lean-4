import FWWeftEnd

/-! A uniform inclusion-maximal extension of the currently passed
    native rows. Search bounds use the encoded request size; the checked
    row widths and candidate prices still refer to the original page. -/
namespace FinalWeave.LoopMax
open Complexity BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next Coast.Native
open Feedback.Native (demand)
open scoped Classical
noncomputable section

variable {X C D : Bits → Bits}

def preserves (p c d : Bits) :=
  ∀ r : Bits, r.length=Shore.width p → demand p c r → demand p d r

/- Input to the inner predicate is (((p,c),d),r). -/
private def lost : Language :=
  {z | let p := pairFst (pairFst (pairFst z))
       let c := pairSnd (pairFst (pairFst z))
       let d := pairSnd (pairFst z)
       let r := pairSnd z
       r.length=Shore.width p ∧ demand p c r ∧ ¬demand p d r}

private theorem lost_P : lost∈P := by
  obtain ⟨_,h⟩ := Shore.contract
  have test : FPPred (fun z => z∈Shore.body) := exists_decisionFn_of_mem_P h.cheap
  have pc := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have p := mem_FP_comp pc pairFst_mem_FP
  have c := mem_FP_comp pc pairSnd_mem_FP
  have d := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have size := FPPred.eq UnaryFn.index ((uniformCompactRowLength_unary 2).comp p)
  have yes := test.comp (mem_FP_pair (mem_FP_pair p c) pairSnd_mem_FP)
  have no := test.comp (mem_FP_pair (mem_FP_pair p d) pairSnd_mem_FP)
  exact (size.and (yes.and no.not)).mem_P

private theorem preserved_iff {q : Polynomial ℕ}
    (bound : ∀ p, Shore.width p≤q.eval p.length) (p c d : Bits) :
    pair (pair p c) d ∉ polyExistsLang q lost ↔ preserves p c d := by
  simp only [mem_polyExistsLang,lost,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · intro safe r len accepts
    have fit := (bound p).trans (polynomial_eval_mono_nat q
      (show p.length ≤ (pair (pair p c) d).length by simp only [pair_length];omega))
    exact Classical.byContradiction (fun no => safe ⟨r,len.trans_le fit,len,accepts,no⟩)
  rintro h ⟨r,_,len,yes,no⟩
  exact no (h r len yes)

theorem preserves_fp (eq : Complexity.P=Complexity.NP) (a : X∈FP) (b : C∈FP) (c : D∈FP) :
    FPPred (fun x => preserves (X x) (C x) (D x)) := by
  obtain ⟨q,contract⟩ := Shore.contract
  have fast : polyExistsLang q lost ∈ P := eq.symm ▸ exists_bound q lost_P
  have test : FPPred (fun z => z∈polyExistsLang q lost) := exists_decisionFn_of_mem_P fast
  exact (test.not.comp (mem_FP_pair (mem_FP_pair a b) c)).of_iff
    (fun _ => preserved_iff contract.bound _ _ _)

private def better : Language :=
  {z | let p := pairFst (pairFst z)
       let c := pairSnd (pairFst z)
       let d := pairSnd z
       d.length≤p.length^3 ∧ preserves p c d ∧ ¬preserves p d c}

private theorem better_P (eq : Complexity.P=Complexity.NP) : better ∈ P := by
  have p := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have c := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have fee := FPPred.le UnaryFn.index ((UnaryFn.length p).pow_const 3)
  exact (fee.and ((preserves_fp eq p c pairSnd_mem_FP).and
    (preserves_fp eq p pairSnd_mem_FP c).not)).mem_P

private theorem max_iff (p c : Bits) :
    (c.length≤p.length^3 ∧ pair p c ∉ polyExistsLang (Polynomial.X^3) better) ↔
      LastStep.maximal p c := by
  simp only [mem_polyExistsLang,Polynomial.eval_pow,Polynomial.eval_X,
    better,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨fee,no⟩
    refine ⟨fee,fun d price safe => ?_⟩
    have fit := price.trans (Nat.pow_le_pow_left
      (show p.length ≤ (pair p c).length by rw [pair_length];omega) 3)
    exact Classical.byContradiction (fun bad => no ⟨d,fit,price,safe,bad⟩)
  intro h
  refine ⟨h.1,?_⟩
  rintro ⟨d,_,price,safe,moved⟩
  exact moved (h.2 d price safe)

theorem maximal_fp (eq : Complexity.P=Complexity.NP) (a : X∈FP) (b : C∈FP) :
    FPPred (fun x => LastStep.maximal (X x) (C x)) := by
  have fast : polyExistsLang (Polynomial.X^3) better∈P :=
    eq.symm ▸ exists_bound _ (better_P eq)
  have test : FPPred (fun z => z∈polyExistsLang (Polynomial.X^3) better) :=
    exists_decisionFn_of_mem_P fast
  have fee := FPPred.le (UnaryFn.length b) ((UnaryFn.length a).pow_const 3)
  exact (fee.and (test.not.comp (mem_FP_pair a b))).of_iff (fun _ => max_iff _ _)

def verifies : Language :=
  {z | let p := pairFst (pairFst z)
       let c := pairSnd (pairFst z)
       let d := pairSnd z
       LastStep.maximal p d ∧ preserves p c d}

theorem verifies_P (eq : Complexity.P=Complexity.NP) : verifies ∈ P := by
  have p := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have c := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  exact ((maximal_fp eq p pairSnd_mem_FP).and (preserves_fp eq p c pairSnd_mem_FP)).mem_P

theorem spec (p c d : Bits) :
    pair (pair p c) d ∈ verifies ↔ LastStep.maximal p d ∧ preserves p c d := by
  simp only [verifies,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

theorem uniform (eq : Complexity.P=Complexity.NP) :
    ∃ G∈FP, ∀ p c : Bits, c.length≤p.length^3 →
      LastStep.maximal p (G (pair p c)) ∧ ∀ r : Bits, r.length=Shore.width p →
        demand p c r → demand p (G (pair p c)) r := by
  obtain ⟨G,fp,ok⟩ := ReturnSearch.selector eq (Polynomial.X^3) (verifies_P eq)
  refine ⟨G,fp,fun p c fee => (spec p c _).mp (ok (pair p c) ?_).2⟩
  obtain ⟨d,top,hold⟩ := LastStep.complete fee
  apply mem_polyExistsLang.mpr
  refine ⟨d,?_,(spec p c d).mpr ⟨top,hold⟩⟩
  rw [Polynomial.eval_pow,Polynomial.eval_X]
  exact top.1.trans (Nat.pow_le_pow_left (by rw [pair_length];omega) _)

end
end FinalWeave.LoopMax
#print axioms FinalWeave.LoopMax.preserves_fp
#print axioms FinalWeave.LoopMax.maximal_fp
#print axioms FinalWeave.LoopMax.verifies_P
#print axioms FinalWeave.LoopMax.uniform
