import PNPBlueprint.SingleClockStepKeepLiteralFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

def rippleMSB : List Bool → List Bool
  | [] => []
  | b::bs => (if bs.all id then !b else b) :: rippleMSB bs

@[simp] theorem rippleMSB_length (l : List Bool) : (rippleMSB l).length = l.length := by
  induction l <;> simp [rippleMSB, *]

private theorem allOnes_value (l : List Bool) :
    l.all id = true ↔ Nat.fromBits l + 1 = 2^l.length := by
  induction l with
  | nil => simp [Nat.fromBits]
  | cons b bs ih =>
    have h := Nat.fromBits_lt_pow_length bs
    cases b
    · simp [List.all_cons, Nat.fromBits, pow_succ]
      have hpow := Nat.two_pow_pos bs.length
      omega
    · simp only [List.all_cons,id_eq,Bool.true_and, Nat.fromBits, List.length_cons, pow_succ,ih]
      simp
      omega

theorem rippleMSB_value (l : List Bool) :
    Nat.fromBits (rippleMSB l) = (Nat.fromBits l + 1) % 2^l.length := by
  induction l with
  | nil => simp [rippleMSB,Nat.fromBits]
  | cons b bs ih =>
    have h := Nat.fromBits_lt_pow_length bs
    have hp := Nat.two_pow_pos bs.length
    by_cases hall : bs.all id = true
    · have hm := (allOnes_value bs).mp hall
      rw [hm, Nat.mod_self] at ih
      cases b
      · have hh : 2^bs.length < 2^bs.length*2 := by omega
        simpa [rippleMSB,hall,Nat.fromBits,pow_succ,hm,ih] using
          (Nat.mod_eq_of_lt hh).symm
      · have hh : 2^bs.length+Nat.fromBits bs+1 = 2^bs.length*2 := by omega
        simp [rippleMSB,hall,Nat.fromBits,pow_succ,ih,hh]
    · have hn : Nat.fromBits bs+1 ≠ 2^bs.length :=
        fun e => hall ((allOnes_value bs).mpr e)
      have hm : Nat.fromBits bs+1 < 2^bs.length :=
        lt_of_le_of_ne (Nat.succ_le_of_lt h) hn
      rw [Nat.mod_eq_of_lt hm] at ih
      cases b
      · have hh : Nat.fromBits bs+1 < 2^bs.length*2 := by omega
        simpa [rippleMSB,hall,Nat.fromBits,pow_succ,ih] using
          (Nat.mod_eq_of_lt hh).symm
      · have hh : 2^bs.length+Nat.fromBits bs+1 < 2^bs.length*2 := by omega
        simp [rippleMSB,hall,Nat.fromBits,pow_succ,ih,Nat.mod_eq_of_lt hh] <;> omega

theorem rippleMSB_exact (l : List Bool) :
    rippleMSB l = Nat.toBits l.length (Nat.fromBits l + 1) := by
  apply Nat.fromBits_inj_of_length_eq
  · simp [Nat.length_toBits]
  · rw [rippleMSB_value,Nat.fromBits_toBits_mod]

def allTrueAfter (l : List Bool) (i : Nat) : Prop :=
  ∀ j < l.length, i < j → l[j]?.getD false = true

private theorem allTrueAfter_zero (b : Bool) (l : List Bool) :
    allTrueAfter (b::l) 0 ↔ l.all id = true := by
  simp only [allTrueAfter,List.length_cons,List.all_eq_true,id_eq]
  constructor
  · intro h a ha
    obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.mp ha
    rw [← hget]
    simpa only [List.getElem?_cons_succ,List.getElem?_eq_getElem hj,Option.getD_some]
      using h (j+1) (by omega) (by omega)
  · intro h j hj hz
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
    have hi : i<l.length := by omega
    simpa only [List.getElem?_cons_succ,List.getElem?_eq_getElem hi,Option.getD_some]
      using h l[i] (List.getElem_mem hi)

private theorem allTrueAfter_cons (b : Bool) (l : List Bool) (i : Nat) :
    allTrueAfter (b::l) (i+1) ↔ allTrueAfter l i := by
  simp only [allTrueAfter,List.length_cons]
  constructor
  · intro h j hj hij
    simpa only [List.getElem?_cons_succ] using h (j+1) (by omega) (by omega)
  · intro h j hj hij
    obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
    simpa only [List.getElem?_cons_succ] using h k (by omega) (by omega)

noncomputable def literalRippleBit (l : List Bool) (i : Nat) : List Bool :=
  @ite _ (allTrueAfter l i) (Classical.propDecidable _)
    [!l[i]?.getD false] [l[i]?.getD false]

private theorem literalRipple_cons (b : Bool) (l : List Bool) (i : Nat) :
    literalRippleBit (b::l) (i+1) = literalRippleBit l i := by
  unfold literalRippleBit
  rw [propext (allTrueAfter_cons b l i)]
  simp only [List.getElem?_cons_succ]

private theorem literalRipple_zero (b : Bool) (l : List Bool) :
    literalRippleBit (b::l) 0 = [if l.all id then !b else b] := by
  unfold literalRippleBit
  rw [propext (allTrueAfter_zero b l)]
  cases l.all id <;> simp

theorem rippleMSB_range (l : List Bool) :
    (List.range l.length).flatMap (literalRippleBit l) = rippleMSB l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
      literalRipple_cons,literalRipple_zero,ih,rippleMSB,List.singleton_append]

theorem literalRippleBit_mem_FP {f : List Bool → List Bool} {I : List Bool → Nat}
    (hf : f ∈ FP) (hI : UnaryFn I) :
    (fun z => literalRippleBit (f z) (I z)) ∈ FP := by
  classical
  have hcarry := (((FPPred.lt hI.lift UnaryFn.index).not.or
    (FPPred.getBit (mem_FP_comp pairFst_mem_FP hf) UnaryFn.index)).forall_lt (UnaryFn.length hf))
  have hr : FPPred (fun z => allTrueAfter (f z) (I z)) := by
    apply hcarry.of_iff
    intro z
    simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,allTrueAfter]
    constructor
    · intro h j hj hlt
      exact (h j hj).resolve_left (fun hh => hh hlt)
    · intro h j hj
      by_cases lt : I z<j
      · exact Or.inr (h j hj lt)
      · exact Or.inl lt
  have hbit := FPPred.getBit hf hI
  have hn := hbit.ite_mem_FP (constFn_mem_FP [false]) (constFn_mem_FP [true])
  unfold literalRippleBit
  apply hr.ite_mem_FP _ (getBit_mem_FP hf hI)
  exact mem_FP_of_eq hn (fun z => by cases (f z)[I z]?.getD false <;> simp_all)

theorem rippleMSB_mem_FP {f : List Bool → List Bool} (hf : f ∈ FP) :
    (fun z => rippleMSB (f z)) ∈ FP := by
  have hh := literalRippleBit_mem_FP (mem_FP_comp pairFst_mem_FP hf) UnaryFn.index
  have rr := flatMap_range_mem_FP hh (UnaryFn.length hf).mem_FP
  simp only [List.length_replicate,Function.comp_apply,pairFst_pair,pairSnd_pair,rippleMSB_range] at rr
  exact rr

def stepTimeLiteral (w : Nat) (row : List Bool) : List Bool :=
  rippleMSB (slotSlice row 2 w)

theorem stepTimeLiteral_mem_FP {W : List Bool → Nat} {row : List Bool → List Bool}
    (hW : UnaryFn W) (hr : row ∈ FP) :
    (fun z => stepTimeLiteral (W z) (row z)) ∈ FP :=
  rippleMSB_mem_FP (slotSlice_mem_FP hr (UnaryFn.const 2) hW)

theorem stepTimeLiteral_exact {k w t : Nat} {Q : Type}
    (state : Nat → Option Q) (row : List Bool) (m : Meta Q)
    (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hs : decodeTrialBits w state row = some (.closure t m a v)) :
    stepTimeLiteral w row = Nat.toBits w (t+1) := by
  have hlen : row.length = trialBitLength k w := by
    by_contra h
    simp [decodeTrialBits,h] at hs
  have hf : (slotSlice row 2 w).length = w := by
    simp only [slotSlice,List.length_take,List.length_drop]
    unfold trialBitLength at hlen
    omega
  have ht := (closure_decoded_original_fields state row t m a v hs).1
  unfold stepTimeLiteral
  rw [rippleMSB_exact,hf,ht]
  rfl


theorem stepTimeLiteral_active_exact {k : Nat} (raw : TMDesc)
    (B deadline t : Nat) (row : List Bool) (m : Meta raw.toTM.Q)
    (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ) (hactive : t < deadline)
    (hs : decodeTrialBits (nativeTrialWidth raw B deadline)
      (nativeTrialDecodeState raw) row = some (.closure t m a v)) :
    Nat.fromBits (stepTimeLiteral (nativeTrialWidth raw B deadline) row) = t+1 := by
  rw [stepTimeLiteral_exact _ _ _ _ _ hs, Nat.fromBits_toBits]
  exact native_width_nat_fits raw B deadline _ (by omega)

#print axioms stepTimeLiteral_mem_FP
#print axioms stepTimeLiteral_exact
#print axioms stepTimeLiteral_active_exact
#print axioms rippleMSB_exact
#print axioms rippleMSB_mem_FP


/-- All three original symbols consumed by the next transition.
The read-only input lookup caps the binary address before unary interpretation. -/
def stepReadTripleLiteral (w k : Nat) (input row : List Bool) : List Bool :=
  initWordBits input (readNatField row (2+2*w) w) ++
    physicalKeepValueBits w k row k ++ physicalKeepValueBits w k row (k+1)

theorem stepReadTripleLiteral_mem_FP {W K : List Bool → Nat} {input row : List Bool → List Bool}
    (hW : UnaryFn W) (hK : UnaryFn K) (hi : input ∈ FP) (hr : row ∈ FP) :
    (fun z => stepReadTripleLiteral (W z) (K z) (input z) (row z)) ∈ FP := by
  have haddr := slotSlice_mem_FP hr ((UnaryFn.const 2).add ((UnaryFn.const 2).mul hW)) hW
  exact Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (initWordBits_binary_mem_FP hi haddr)
      (physicalKeepValueBits_mem_FP hW hK hK hr))
    (physicalKeepValueBits_mem_FP hW hK (hK.add (UnaryFn.const 1)) hr)

theorem stepReadTripleLiteral_exact {k w t : Nat} {Q : Type}
    (state : Nat → Option Q) (input row : List Bool) (m : Meta Q)
    (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hs : decodeTrialBits w state row = some (.closure t m a v)) :
    stepReadTripleLiteral w k input row =
      initialValueBits ((Tape.init (input.map Γ.ofBool)).cells m.inputHead) ++
      initialValueBits (v (.inr false)) ++ initialValueBits (v (.inr true)) := by
  have hlen : row.length = trialBitLength k w := by
    by_contra h
    simp [decodeTrialBits,h] at hs
  obtain ⟨_,_,hi,_,_,_,hv⟩ := closure_decoded_original_fields state row t m a v hs
  let p : Fin (k+2) := ⟨k,by omega⟩
  let q : Fin (k+2) := ⟨k+1,by omega⟩
  have hsp : slot p = (.inr false : Fin k ⊕ Bool) := by simp [slot,p]
  have hsq : slot q = (.inr true : Fin k ⊕ Bool) := by simp [slot,q]
  have hp := physicalKeepValueBits_exact w row hlen p
  have hq := physicalKeepValueBits_exact w row hlen q
  change physicalKeepValueBits w k row k = _ at hp
  change physicalKeepValueBits w k row (k+1) = _ at hq
  unfold stepReadTripleLiteral
  rw [initWordBits_exact, ← hi,hp,hq,hsp,hsq,← hv]

#print axioms stepReadTripleLiteral_mem_FP
#print axioms stepReadTripleLiteral_exact

end PNPBlueprint.FixedAlternation.NativeSafety
