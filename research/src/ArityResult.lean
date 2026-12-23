import ArityLedger

/-! A single whole-board result. The old verifier is used to state correctness, never called in the downstream evaluator. The two bills here are the actual fixed probe, not the price of the geometric witness. -/
namespace KnotRoundTrip.Next.Scope.Arity
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v x y z w h : W}

open Thread (leading)
open BarrierRoundTrip.Positive (validPacket)
open BarrierRoundTrip.Positive.Lap (RunsOn precision fullPrice ledger)

def delivered (z a w : W) :=
  (a.length=frame z ∧ named z (pairFst w) ∧ (leading a (pairFst w) ∨ a=pairFst w)) ∧
  w=BarrierRoundTrip.Positive.pack a (pairFst w)
theorem public_answer (x a w : W) : delivered (word x) a w ↔ validPacket x a w := by
  rw [delivered,frame_size,correct,validPacket,BarrierRoundTrip.Positive.witness]
  apply and_congr_left
  intro _
  change (_ ∧ _ ∧ applicable _ _) ↔ _
  rw [rule]
  exact ⟨fun k => ⟨k.1,k.2.1,k.2.2.2⟩,
    fun k => ⟨k.1,k.2.1,k.1.trans k.2.1.1.symm,k.2.2⟩⟩
def publicLanguage : Language :=
  {p | delivered (pairFst (pairFst p)) (pairSnd (pairFst p)) (pairSnd p)}
theorem public_P : publicLanguage∈P := by
  have z := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have b := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have T := FPPred.eq (UnaryFn.length a) (frame_fp.comp z)
  have K := (Thread.leading_fp a b).or (Board.eq_fp a b)
  have F := Board.eq_fp pairSnd_mem_FP (BarrierRoundTrip.Positive.pack_fp a b)
  exact FPPred.mem_P ((T.and ((named_fp z b).and K)).and F)

theorem package :
    NPComplete ThreeSAT.language ∧ Elevator.Middle.language∈P ∧
    (∀ x, Elevator.Middle.asks (word x) ↔ x∈ThreeSAT.language) ∧
    (word∈FP ↔ P=NP) ∧
    (∀ x y, word x=word y ↔ ∀ a w, validPacket x a w ↔ validPacket y a w) ∧
    publicLanguage∈P ∧ (∀ x a w, delivered (word x) a w ↔ validPacket x a w) ∧
    (∀ d, emit d∈FP ∧ ∀ x, same (reverse d (word x)) (source x) ∧
      reprint (readWidth (word x)) (reverse d (word x))=word x) ∧
    (¬∃ H : W → W, ∀ x, Thread.best x (H (compress x))) ∧
    ∃ H, complete H ∧ ∀ x, terminal H x ∧
      (ledger (run H) x).second.price (precision x)=0 ∧
      (ledger (run H) x).total (precision x)=fullPrice x :=
  ⟨ThreeSAT.NPComplete_language,Elevator.Middle.in_P,meaning,cost,exact_public,public_P,public_answer,
    fun d => ⟨both_fp d,fun x => ⟨fun a => (reverses _ _ a).trans (reconstructed x a),
      closed x d⟩⟩,no_old_peak,unrestricted,time_free⟩

theorem under_equality (eq : P=NP) :
    ∃ (s : PNP.Weaving.Supply) (H : W → W), H∈FP ∧ complete H ∧ RunsOn (fun _ => True) (run H) ∧
      ∀ x, terminal H x ∧
        let u := LapPrice.joint s (ledger (run H) x)
        let q := precision x
        u.precise q ∧ u.first.price q=fullPrice x ∧ u.second.price q=0 ∧
        u.charge q=fullPrice x ∧
        ∀ v : PNP.ArithmeticTransfer.Joint s (Shores.span x), v.precise q → u.charge q ≤ v.charge q := by
  obtain ⟨s⟩ := PNP.ArithmeticTransfer.supply_of_collapse eq
  obtain ⟨H,g,v,r⟩ := efficient.mpr eq
  exact ⟨s,H,g,v,r,fun x => ⟨exceptional v _,full v _ _⟩⟩

end
end KnotRoundTrip.Next.Scope.Arity
