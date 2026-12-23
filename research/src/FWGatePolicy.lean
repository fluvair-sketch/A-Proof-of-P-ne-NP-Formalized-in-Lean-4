import FWPayload
import FWAngleGate

/-! Uniform safe gate. It may release a ticket whenever a polynomially
    generated list actually exhibits a better candidate. No oracle for
    the best address is used. The gate works on all encoded words. -/
namespace FinalWeave.Policy
open Complexity BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section

def larger (x a b : W) := Thread.candidate x b ∧ Thread.leading a b
def uncovered (m : W → ℕ → W) (x a : W) :=
  Thread.candidate x a ∧ ¬larger x a (Shores.repeated x false) ∧
    ∀ i < x.length+2, ¬larger x a (m x i)
def gate (m : W → ℕ → W) (x a : W) := decide (uncovered m x a)

theorem larger_fp {X A B : W → W} (x : X∈FP) (y : A∈FP) (z : B∈FP) :
    FPPred (fun t => larger (X t) (A t) (B t)) :=
  (Thread.candidate_fp x z).and (Thread.leading_fp y z)

def Fast (m : W → ℕ → W) :=
  ∀ {X : W → W} {l : W → ℕ}, X ∈ FP → UnaryFn l → (fun t => m (X t) (l t))∈FP

theorem public_gate (m : W → ℕ → W) (fp : Fast m) : Thread.Public (gate m) := by
  have zero := mem_FP_comp pairFst_mem_FP (Shores.repeated_fp false)
  have base := larger_fp pairFst_mem_FP pairSnd_mem_FP zero
  have xx := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have aa := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have step := (larger_fp xx aa (fp xx UnaryFn.index)).not
  have all := FPPred.forall_lt ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 2)) step
  refine ((Thread.candidate_fp pairFst_mem_FP pairSnd_mem_FP).and
      (base.not.and all)).of_iff fun t => ?_
  rw [gate,decide_eq_true_iff]
  simp only [uncovered, Function.comp_apply,pairFst_pair,
    pairSnd_pair,List.length_replicate]

theorem none_better {x a : W} (b : Thread.best x a) (y : W) : ¬larger x a y := by
  intro h
  exact (b.2 y h.1).not_gt ((Thread.leading_iff a y h.2.1).mp h.2)

theorem safe {g : W → W} (built : ∀ x, Thread.Built x (g x))
    (m : W → ℕ → W) (x : W) : Plain.sound x (g x) (gate m x) := by
  intro a port hit
  have vertex := ((built x).2.1 a).mpr (Thread.allowed.mp port)
  apply ((built x).2.2 a vertex).mpr
  intro b
  have rejected : gate m x a=true :=
    decide_eq_true (show uncovered m x a from ⟨b.1,none_better b _,fun _ _ => none_better b _⟩)
  exact Bool.false_ne_true (hit.symm.trans rejected)

/-- A list suffices when it supplies a witness no smaller than each
    concrete witness of the same length. Values at empty lengths are free. -/
def Tops (x : W) (c : W → ℕ → W) :=
  ∀ w, SAT.ThreeSAT.Witness x w →
    SAT.ThreeSAT.Witness x (c x w.length) ∧ (c x w.length).length=w.length ∧
      w≤c x w.length
def menu (c : W → ℕ → W) (x : W) (i : ℕ) := Payload.top x (c x i)

theorem menu_fast {c : W → ℕ → W} (fp : Fast c) : Fast (menu c) :=
  fun x b => Payload.top_fp x (fp x b)

theorem exact_gate {x y : W} (built : Thread.Built x y)
    {c : W → ℕ → W} (ok : Tops x c) : Plain.price x y (gate (menu c) x)=1 := by
  apply (Plain.cheapest built _).mpr
  intro a port live
  apply Bool.eq_false_iff.mpr
  intro h
  have u := of_decide_eq_true h
  have v := (built.2.1 _).mpr (Thread.allowed.mp port)
  apply (built.2.2 _ v).mp live
  refine ⟨u.1,fun b can => ?_⟩
  by_contra! ab
  rcases can.2 with z|⟨side,wit⟩
  · subst b
    exact u.2.1 ⟨can,(Thread.leading_iff _ _ (u.1.1.trans can.1.symm)).mpr ab⟩
  let i := (Shores.payload b).length
  obtain ⟨w,size,high⟩ := ok _ wit
  have new := Payload.candidate w
  have above : b ≤ menu c x i :=
    Payload.dominates can.1 side size.symm high (SAT.ThreeSAT.witness_length_le _ _ w)
  have ib : i≤x.length+1 := SAT.ThreeSAT.witness_length_le _ _ wit
  exact u.2.2 i (Nat.lt_succ_of_le ib)
    ⟨new,(Thread.leading_iff _ _ (u.1.1.trans new.1.symm)).mpr (ab.trans_le above)⟩

end
end FinalWeave.Policy
#print axioms FinalWeave.Policy.safe
#print axioms FinalWeave.Policy.public_gate
#print axioms FinalWeave.Policy.exact_gate
