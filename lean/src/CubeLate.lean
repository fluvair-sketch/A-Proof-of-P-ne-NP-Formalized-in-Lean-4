import CubeInitWords
import OwnPortSource

/-! A second compulsory class, different from every time-zero KEEP
and from all head INIT names. The name is selected with no board,
time list, hidden table or minimal core as part of the input. -/
namespace KnotRoundTrip.Next.Saturation.Semantic
open Complexity Complexity.TM Complexity.CircuitCode BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
open CoastlineQ.Own CoastlineQ.Own.Port Feedback.Native
open PNP.Replay (Slot)
open scoped Classical
noncomputable section
variable {E j t : ℕ} {M : TM j} {x : Qualified M} {b : Board E} {p c y : W} {R : W → W}

def late (p y : W) := let w := 2*p.length+3
                      slotSlice y 2 w ≠ Nat.toBits w 0

theorem late_fp {P Y : W → W} (a : P∈FP) (f : Y∈FP) :
    FPPred (fun s => late (P s) (Y s)) := by
  let w := ((UnaryFn.const 2).mul (UnaryFn.length a)).add (UnaryFn.const 3)
  exact (nativeStepWordEq_FP (slotSlice_mem_FP f (UnaryFn.const 2) w)
    (fixedNatBits_mem_FP w (UnaryFn.const 0))).not

theorem clock_bit {P : CoastlineQ.Quant.Packet}
    (len : P.w=2*p.length+3) (e : Slice.Decoded P t y) : late p y ↔ t≠0 := by
  obtain ⟨m,a,v,d⟩ := e
  have first := (Coast.Native.closure_decoded_original_fields _ _ _ _ _ _ d).1
  have size : y.length=Coast.Native.trialBitLength 2 P.w := by
    unfold Coast.Native.decodeTrialBits at d
    split at d
    · contradiction
    exact not_not.mp (by assumption)
  have width : (slotSlice y 2 P.w).length=P.w := by
    rw [slotSlice,List.length_take,List.length_drop,size,Coast.Native.trialBitLength];omega
  unfold late
  dsimp only
  rw [←len]
  apply not_congr
  have hold : t=Nat.fromBits (slotSlice y 2 P.w) := first
  constructor
  · intro eq
    rw [hold,eq,Nat.fromBits_toBits (Nat.two_pow_pos _)]
  intro k
  exact Nat.fromBits_inj_of_length_eq (width.trans (Nat.length_toBits _ _).symm)
    (hold.symm.trans (k.trans (Nat.fromBits_toBits (Nat.two_pow_pos _)).symm))

theorem earlier {pad : ℕ} (a : Head.uses (Select.packet M pad) y) :
    ¬late (Shore.page M pad) y := by
  obtain ⟨b,v,eq,_⟩ := a
  exact fun e => (clock_bit (P:=Select.packet M pad) (t:=0) (Shore.time_level M pad)
    ⟨_,b,v,eq⟩).mp e rfl

def search (R : W → W) : Language :=
  {s | Cube.Solo (pairFst s) (pairSnd s) ∧ late (pairFst s) (R s)}
theorem search_P (e : Complexity.P=Complexity.NP) (fp : R∈FP) : search R∈Complexity.P :=
  ((Cube.solo_fp e pairFst_mem_FP pairSnd_mem_FP).and (late_fp pairFst_mem_FP fp)).mem_P

theorem witnesses (Epos : 0<E) (o : Port.Origin M x b) (a : Crossing.contest R) :
    b.page∈polyExistsLang Coast.power (search R) := by
  obtain ⟨eq,d,inj,slots⟩ := o
  obtain ⟨i,nonzero⟩ : ∃ i : Slot E, d i≠0 := by
    let l : Slot E := ⟨0,Nat.two_pow_pos _⟩
    let r : Slot E := ⟨1,Nat.one_lt_two_pow (Nat.ne_of_gt Epos)⟩
    by_contra! none
    exact Nat.zero_ne_one (congrArg Fin.val (inj ((none l).trans (none r).symm)))
  have link : (packet M x).w=2*b.page.length+3 := by
    rw [eq];rfl
  have time := (clock_bit link (Slice.decoded M x (slots i).2.2)).mpr nonzero
  refine ⟨(b.codes i).encode,?_,?_⟩
  · simpa only [Coast.power,Polynomial.eval_pow,Polynomial.eval_X] using b.short i
  simp only [search,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,b.forced a]
  exact ⟨⟨_,(Cube.main_row b i).2⟩,time⟩

theorem choose_late (e : Complexity.P=Complexity.NP) (fp : R∈FP) (a : Crossing.contest R) :
    ∃ H∈FP, ∀ (E j : ℕ) (M : TM j) (x : Qualified M) (b : Board E),
      0<E → Port.Origin M x b → (∃ c, Cube.Fault b.page c (H b.page)) ∧ late b.page (H b.page) := by
  obtain ⟨G,cheap,get⟩ := ReturnSearch.selector e Coast.power (search_P e fp)
  refine ⟨_,mem_FP_comp (mem_FP_pair id_mem_FP cheap) fp,fun E j M x b n o => ?_⟩
  obtain ⟨l,h⟩ := get _ (witnesses n o a)
  simp only [search,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] at h
  rw [Coast.power,Polynomial.eval_pow,Polynomial.eval_X] at l
  obtain ⟨⟨r,wide,solo⟩,lateRow⟩ := h
  have fault : Cube.Fault b.page (G b.page) r := ⟨l,wide,solo⟩
  have hit := Cube.forced_answer b.valid a fault
  refine ⟨⟨G b.page,?_⟩,lateRow⟩
  change Cube.Fault b.page (G b.page) (defend R b.page (G b.page))
  rwa [hit]

end
end KnotRoundTrip.Next.Saturation.Semantic
