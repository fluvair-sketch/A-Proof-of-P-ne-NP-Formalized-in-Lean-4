import OwnSelectProofCode
import Complexitylib.Models.TuringMachine.SpaceTime.Internal.Reachability

/-! Selected rows include the KEEP implication entering a halt.
Propagation below uses this last edge as well as all earlier edges.
It requires neither the sign of the packet nor its qualification. -/
namespace CoastlineQ.Own.Select
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {P : Packet} {B t : ℕ} {I : BoolInv 2 P.D.toTM.Q}

private def required {Q : Type} : Trial 2 Q → Prop
  | .initial _ | .closure .. => True
  | .forbid .. => False

private theorem first_bit {r : Bits} (len : 2 ≤ r.length) (tag : readNatField r 0 2 < 2) :
    keep r := by
  cases r with
  | nil => rfl
  | cons a r =>
    cases a with
    | false => rfl
    | true =>
      cases r with
      | nil => exact False.elim ((by decide : ¬ 2 ≤ [true].length) len)
      | cons b r =>
        cases b
        · change 2 < 2 at tag
          omega
        change 3 < 2 at tag
        omega

private theorem kept {r : Bits} {v : Trial 2 P.D.toTM.Q}
    (len : r.length = trialBitLength 2 P.w)
    (dec : decodeTrialBits P.w P.state r = some v) (need : required v) :
    keep r := by
  apply first_bit (by rw [len,trialBitLength]; omega)
  unfold decodeTrialBits at dec
  rw [ite_eq_right (not_not.mpr len)] at dec
  dsimp only at dec
  split at dec
  · rename_i e
    rw [e]
    decide
  · rename_i e
    rw [e]
    decide
  · cases e : P.state (readNatField r (2+P.w) P.w) <;> simp [e,Option.bind] at dec
    subst v
    exact False.elim need
  contradiction

private def passes (P : Packet) (I : BoolInv 2 P.D.toTM.Q) :=
  ∀ r : Bits, r.length = trialBitLength 2 P.w → keep r →
    testTrialBits P.D.toTM P.cfg P.d P.w P.state I r = true

private theorem tagged (cover : TrialCodecCovers (k := 2) B P.d P.w P.state)
    (ok : passes P I) (v : Trial 2 P.D.toTM.Q) (need : required v)
    (fit : trialAtMost B P.d v) : testTrial P.D.toTM P.cfg P.d I v = true := by
  obtain ⟨r,len,dec⟩ := cover v fit
  have row := ok r len (kept (P := P) len dec need)
  rwa [testTrialBits_valid _ _ _ _ _ _ _ _ dec] at row

private theorem propagate (codec : Stop.Codec P)
    (room : ∃ b, metaAtMost b (viewMeta P.cfg) ∧ b+P.d < 2^P.w)
    (ok : passes P I) {c : Cfg 1 P.D.toTM.Q} (path : P.D.toTM.reachesIn t P.cfg c)
    (small : t ≤ P.d) (a : Addr) (inj : Function.Injective a)
    (fit : ∀ i, addressAtMost (2^P.w-1) (a i)) :
    I t (viewMeta c) a (fun i => viewCell c (a i)) = true := by
  obtain ⟨B,base,full,cover⟩ := Reach.capacity codec room
  rw [← full] at fit
  induction t generalizing c a with
  | zero =>
    obtain rfl := TM.reachesIn_zero_iff.mp path
    have row := tagged cover ok (.initial a) trivial fit
    rw [testTrial,ite_eq_left ((distinctB_correct _).mpr inj)] at row
    exact row
  | succ t ih =>
    obtain ⟨p,old,last⟩ := TM.reachesIn_prefix_internal path (Nat.le_succ t)
    rw [Nat.add_sub_cancel_left] at last
    have step : P.D.toTM.step p = some c := by
      obtain ⟨q,s,e⟩ := TM.reachesIn_succ_iff.mp last
      exact s.trans (congrArg some (TM.reachesIn_zero_iff.mp e))
    have bounded := probeExactRadius ((probeExact_iff _ _ _ _).mpr old) base
    obtain ⟨_,heads,letters⟩ := exactLocalStep step (TM.input_cells_eq_of_reachesIn old)
    let loc := extendAddr (viewMeta p) a
    let v : Fin 2 ⊕ Bool → Γ := fun i => viewCell p (loc i)
    have fits (i : Fin 2 ⊕ Bool) : addressAtMost (B+P.d) (loc i) := by
      cases i with
      | inl i => exact fit i
      | inr side =>
        cases side
        · exact bounded.2.1.trans (Nat.add_le_add_left (by omega) B)
        exact bounded.2.2.trans (Nat.add_le_add_left (by omega) B)
    have prev : NativeJoin.prior I t (viewMeta p) a v = true := by
      apply (testAllKeep_iff _).mpr
      intro O _
      dsimp only
      split
      · rename_i good
        exact ih old (by omega) _ ((distinctB_correct _).mp good) (fun _ => fits _)
      rfl
    have agree : Consistent loc v := fun _ _ e => congrArg (viewCell p) e
    have active : Staged.active P t (viewMeta p) a v :=
      ⟨small,P.D.toTM.state_ne_qhalt_of_step step,(distinctB_correct _).mpr inj,
        (consistentB_correct _ _).mpr agree⟩
    have row := tagged cover ok (.closure t (viewMeta p) a v) trivial ⟨small,bounded,fit⟩
    have state : viewMeta c = Staged.after P (viewMeta p) v := heads
    have values : (fun i => viewCell c (a i)) = Staged.contents P (viewMeta p) a v :=
      funext fun i => letters (a i)
    rw [state,values]
    exact (Stop.transition P I _ _ _ _).mp row active prev

variable {j : ℕ} (A : TM j) (pad : ℕ)

theorem terminal {C : RawCircuit}
    (h : ∀ r : Bits, r.length = Shore.width (Shore.page A pad) → keep r →
      Shore.rawTest (Shore.page A pad) C.encode r = [true])
    {t : ℕ} {c : Cfg 1 (machine A).toTM.Q}
    (path : (machine A).toTM.reachesIn t (packet A pad).cfg c)
    (small : t ≤ (packet A pad).d) (a : Addr) (inj : Function.Injective a)
    (fit : ∀ i, addressAtMost (2^(packet A pad).w-1) (a i)) :
    inv (packet A pad) C t (viewMeta c) a (fun i => viewCell c (a i)) = true := by
  refine propagate (codec A pad) (space A pad) ?_ path small a inj fit
  intro r len tag
  have pass := h r (len.trans (Shore.packet_length A pad).symm) tag
  rw [Shore.worker] at pass
  exact (List.cons.inj pass).1

end
end CoastlineQ.Own.Select
#print axioms CoastlineQ.Own.Select.terminal
