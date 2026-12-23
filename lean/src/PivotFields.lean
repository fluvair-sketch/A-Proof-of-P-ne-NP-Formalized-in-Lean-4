import PivotSignal

/-! Relate the accessible guard bits to the original decoder. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {x y z p r c : Bits} {d j k t w u b : ℕ} {D : TMDesc}

variable {m : Meta D.toTM.Q} {a : Fin 2 → Writable} {v : Fin 2 ⊕ Bool → Γ}
def target (_w : ℕ) (a : Fin 2 → Writable) :=
  distinctB a=true ∧ ∃ i, a i=.out 1

theorem words (w : ℕ) (l : 2+5*w+2*(w+1)≤r.length) (i : Fin 2) :
    atSlot w r i=Coast.Native.keepAddressBits w (address (initialAddr w r i)) := by
  have h (x : Writable) : keepAddressBits w x=Coast.Native.keepAddressBits w (address x) := by
    cases x <;> rfl
  rw [←h]
  exact (decoded_addr_slice w r i l).symm

theorem finite (w : ℕ) (r : Bits) (i : Fin 2) :
    Coast.Native.addressAtMost (2^w-1) (address (initialAddr w r i)) := by
  have upper (j) : readNatField r j w<2^w := by
    unfold readNatField
    exact (Nat.fromBits_lt_pow_length _).trans_le
      (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  unfold initialAddr
  dsimp only;split <;> exact Nat.le_sub_one_of_lt (upper _)

theorem target_iff (h : 0<w) (l : 2+5*w+2*(w+1)≤r.length) :
    (atSlot w r 0≠atSlot w r 1 ∧
      (atSlot w r 0=keepAddressBits w (.out 1) ∨ atSlot w r 1=keepAddressBits w (.out 1))) ↔
    target w (initialAddr w r) := by
  have t (i : Fin 2) :
      atSlot w r i=keepAddressBits w (.out 1) ↔ initialAddr (k:=2) w r i=.out 1 := by
    rw [words _ l]
    change _=Coast.Native.keepAddressBits w (address (.out 1)) ↔ _
    refine ⟨fun e => injective (Coast.Native.addresses (finite _ _ _) ?_ e),fun e => by rw [e]⟩
    change 1≤2^w-1
    have := Nat.one_lt_two_pow (show w≠0 by omega);omega
  have f : atSlot w r 0≠atSlot w r 1 ↔ Function.Injective (initialAddr (k:=2) w r) := by
    rw [words _ l,words _ l]
    constructor
    · intro k i j e
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (k (congrArg (fun a => Coast.Native.keepAddressBits w (address a)) e))
      · exact False.elim (k (congrArg (fun a => Coast.Native.keepAddressBits w (address a)) e.symm))
      rfl
    intro g e
    have eq := injective (Coast.Native.addresses (finite _ _ _) (finite _ _ _) e)
    exact (by decide : (0 : Fin 2)≠1) (g eq)
  rw [f,t,t,target,distinctB_correct]
  apply and_congr_right
  intro _
  constructor
  · rintro (x|x)
    · exact ⟨0,x⟩
    exact ⟨1,x⟩
  rintro ⟨i,x⟩
  fin_cases i
  · exact Or.inl x
  exact Or.inr x

theorem clock_match (h : 0<w) (l : 2+w≤r.length) :
    (stamp w r≠Nat.toBits w 0 ∧ nativeBinaryLess (stamp w r) (endWord w)) ↔
     0<readNatField r 2 w ∧ readNatField r 2 w<2^(w-1) := by
  have x : (stamp w r).length=(endWord w).length := by
    rw [stamp,slotSlice,List.length_take,List.length_drop,endWord,List.length_cons,
      List.length_replicate];omega
  unfold Ne
  rw [nativeBinaryLess_exact,and_iff_right x,cut]
  rw [stamp,number l (Nat.two_pow_pos _),Nat.pos_iff_ne_zero];rfl

theorem test (b : D.toTM.Q) (g : D.w<w)
    (d : decodeTrialBits w (nativeTrialDecodeState D) r=some (.closure t m a v)) :
    tag D.w b.val w r ↔ consistentB (extendAddr m a) v=true ∧ target w a ∧
      m.state=b ∧ m.outHead=1 ∧ 0<t ∧ t<2^(w-1) := by
  have k := (rawStepTagOK_exact D w 2 r).mpr ⟨_,_,_,_,d⟩
  have l := k.1; unfold trialBitLength at l
  have pos : 0<w := by omega
  obtain ⟨u,s,_,_,o,h,_⟩ := closure_decoded_original_fields _ _ _ _ _ _ d
  have state : readNatField r (2+w) w=m.state.val := by
    unfold nativeTrialDecodeState at s
    split at s
    · exact congrArg Fin.val (Option.some.inj s)
    cases s
  have bnd : b.val<2^w := lt_of_le_of_lt (Nat.le_of_lt_succ b.isLt)
    (Nat.pow_lt_pow_right (by decide) g)
  have q : m.state.val=b.val ↔ m.state=b := ⟨Fin.ext,congrArg Fin.val⟩
  rw [tag,and_iff_right k,stepOldConsistent_exact D _ _ _ _ d,←and_assoc
    (a:=atSlot w r 0≠atSlot w r 1),target_iff pos (by omega),
    number (by omega) bnd,number (by omega) (Nat.one_lt_two_pow (by omega : w≠0)),
    clock_match pos (by omega),state,q,←o,←u,←h]

end
end KnotRoundTrip.Next.Shore.Pivot
