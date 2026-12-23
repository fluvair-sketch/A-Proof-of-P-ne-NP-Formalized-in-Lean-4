import OriginLayers
import CoastReal

/-! A useful control on the actual Q checker. A run may eventually accept. Until its first halt, a set of challenges missing a single transition time can be passed by the exact prefix ending there. This assertion does not assume the decoder is globally correct. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

namespace Slice
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
variable {D : TMDesc} {B w d i t T : ℕ} {c f : Cfg 1 D.toTM.Q}
variable {state : ℕ → Option D.toTM.Q}

def truncated (D : TMDesc) (w : ℕ) (c : Cfg 1 D.toTM.Q) (i : ℕ) (x : Coast.Native.Bits) :=
  decide (Nat.fromBits (x.take w) ≤ i) && snapshot D w c x
theorem stamp (m : Meta D.toTM.Q) (a : Addr) (b : Ink) (r : t<2^w) :
    Nat.fromBits ((query D w t m a b).take w)=t := by
  simp only [format,typedInvHeader,List.append_assoc]
  rw [List.take_left' (Nat.length_toBits _ _),Nat.fromBits_toBits r]
theorem evaluate {m : Meta D.toTM.Q} {a : Addr} {b : Ink} (v : D.w<w) (u : NativeFits w t m a) :
    applyAt D w (truncated D w c i) t m a b = true ↔
    t ≤ i ∧ ActualTraceInv D.toTM c t m a b := by
  have r := recovers (c:=c) v m a b u
  simp only [applyAt,truncated,Bool.and_eq_true,stamp _ _ _ u.1,decide_eq_true_eq]
  exact and_congr Iff.rfl r

def index (w : ℕ) (state : ℕ → Option D.toTM.Q) (r : Coast.Native.Bits) :=
  match decodeTrialBits (k:=2) w state r with
  | some (.closure t _ _ _) => t
  | _ => 0

private theorem raw (r : Coast.Native.Bits) (u w : ℕ) : readNatField r u w<2^w := by
  unfold readNatField
  exact (Nat.fromBits_lt_pow_length _).trans_le
    (Nat.pow_le_pow_right (by decide) (List.length_take_le ..))

theorem passes (b : metaAtMost B (viewMeta c)) (q : B+d<2^w) (v : D.w<w)
    (run : D.toTM.reachesIn T c f) (low : i < T) (r : Coast.Native.Bits)
    (miss : index (D:=D) w state r≠i) :
    check D w d c state (truncated D w c i) r=true := by
  unfold check testTrialBits
  unfold index at miss
  cases y : decodeTrialBits (k:=2) w state r with
  | none => rfl
  | some e =>
    cases e with
    | initial a =>
      simp only [testTrial]
      split
      · have h := decoded_initial_addr state r a y
        obtain ⟨k,l,m⟩ := b
        refine (evaluate v ⟨by omega,by omega,by omega,by omega,?_⟩).mpr ?_
        · rw [h]
          intro j
          unfold initialAddr;dsimp only
          split <;> exact Nat.le_sub_one_of_lt (raw ..)
        exact ⟨Nat.zero_le _,c,rfl,rfl,fun _ => rfl⟩
      rfl
    | closure t m a u =>
      rw [y] at miss
      change t≠i at miss
      let P : Packet := ⟨D,w,d,c,state⟩
      obtain ⟨a₀,_⟩ := Early.oldFits (P:=P) y
      simp only [testTrial]
      try dsimp only
      split
      · next act =>
          obtain ⟨l,h,g,k⟩ := act
          split
          · next prior =>
              have useOne (s : Fin 2 → Fin 2 ⊕ Bool)
                  (ord : StrictMono (fun j => rowIndex (s j)))
                  (inj : Function.Injective (fun j => extendAddr m a (s j))) :
                  t ≤ i ∧ ActualTraceInv D.toTM c t m (fun j => extendAddr m a (s j))
                    (fun j => u (s j)) := by
                apply (evaluate v ?_).mp
                · obtain ⟨O,ho,rfl⟩ := all_mono_selectors_covered s ord
                  have seen := (testAllKeep_iff _).mp prior O ho
                  simpa only [ite_eq_left ((distinctB_correct _).mpr inj)] using seen
                refine ⟨a₀.1,a₀.2.1,a₀.2.2.1,a₀.2.2.2.1,fun j => ?_⟩
                change addressAtMost (2^w-1) (extendAddr m a (s j))
                cases s j with
                | inl b => exact a₀.2.2.2.2 b
                | inr o => cases o
                           · exact Nat.le_sub_one_of_lt a₀.2.2.1
                           · exact Nat.le_sub_one_of_lt a₀.2.2.2.1
              have inj := (distinctB_correct _).mp g
              have early := (useOne Sum.inl (fun _ _ e => e) inj).1
              have next := actualTraceAdvance D.toTM c d (by decide : 0<2) t l m a u h inj
                ((consistentB_correct _ _).mp k) (fun s e y => (useOne s e y).2)
              have step := next
              obtain ⟨cf,f,e,_⟩ := step
              obtain ⟨x₀,x₁,x₂⟩ := probeExactRadius f b
              refine (evaluate v ?_).mpr ⟨by omega,next⟩
              rw [e]
              exact ⟨by omega,by omega,by omega,by omega,a₀.2.2.2.2⟩
          · rfl
      · rfl
    | forbid t m a u =>
      obtain ⟨r₀,r₁,r₂,r₃,h⟩ := forbid_fields state r t m a u y
      have fit : NativeFits w t m a := by
        rw [r₀]
        refine ⟨raw ..,by rw [r₁];exact raw ..,by rw [r₂];exact raw ..,
          by rw [r₃];exact raw ..,?_⟩
        rw [h]
        intro j; unfold initialAddr;dsimp only
        split <;> exact Nat.le_sub_one_of_lt (raw ..)
      simp only [testTrial]
      split
      · next k =>
          simp only [Bool.not_eq_true']
          apply Bool.eq_false_iff.mpr
          intro p
          obtain ⟨l,cf,hf,g,_⟩ := (evaluate v fit).mp p
          have endAt : D.toTM.halted cf := by
            change (viewMeta cf).state=D.toTM.qhalt
            rw [←g];exact k.2.1
          have t' := D.toTM.reachesIn_le_halt run ((probeExact_iff ..).mp hf) endAt
          omega
      rfl
end Slice

end
end KnotRoundTrip.Next.Feedback
