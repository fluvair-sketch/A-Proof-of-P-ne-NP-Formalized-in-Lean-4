import PivotTime

/-! A short program recognizes the designated active write using
only the current word and row. The pad and the old trajectory are
not among its inputs. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {x y z p r c : Bits} {d j k t w u b : ℕ} {D : TMDesc}

def atSlot (w : ℕ) (r : Bits) (i : Fin 2) :=
  slotSlice r (2+5*w+i.val*(w+1)) (w+1)
def stamp (w : ℕ) (r : Bits) := slotSlice r 2 w
def endWord (w : ℕ) := true::List.replicate (w-1) false
def tag (u b w : ℕ) (r : Bits) :=
  rawStepTagOK w 2 u r ∧ stepOldConsistent w 2 r ∧
  atSlot w r 0 ≠ atSlot w r 1 ∧
  (atSlot w r 0=keepAddressBits w (.out 1) ∨ atSlot w r 1=keepAddressBits w (.out 1)) ∧
  slotSlice r (2+w) w=Nat.toBits w b ∧ slotSlice r (2+4*w) w=Nat.toBits w 1 ∧
  stamp w r≠Nat.toBits w 0 ∧ nativeBinaryLess (stamp w r) (endWord w)

variable {W : Bits → ℕ} {R : Bits → Bits}
theorem stamp_fp (h : UnaryFn W) (g : R∈FP) : (fun z => stamp (W z) (R z))∈FP :=
  slotSlice_mem_FP g (UnaryFn.const 2) h
theorem tag_fp (u b : ℕ) (h : UnaryFn W) (g : R∈FP) :
    FPPred (fun z => tag u b (W z) (R z)) := by
  have f (i : Fin 2) : (fun z => atSlot (W z) (R z) i)∈FP :=
    slotSlice_mem_FP g (((UnaryFn.const 2).add ((UnaryFn.const 5).mul h)).add
      ((UnaryFn.const i.val).mul (h.add (UnaryFn.const 1)))) (h.add (UnaryFn.const 1))
  have a := rawStepTagOK_FP h (UnaryFn.const 2) (UnaryFn.const u) g
  have l := stepOldConsistent_FP h (UnaryFn.const 2) g
  have t := (nativeStepWordEq_FP (f 0) (f 1)).not
  have y := fixedNatBits_mem_FP h (UnaryFn.const 1)
  have addr : (fun z => keepAddressBits (W z) (.out 1))∈FP :=
    Cobham.appendFn_mem_FP (constFn_mem_FP [true]) y
  have v := (nativeStepWordEq_FP (f 0) addr).or (nativeStepWordEq_FP (f 1) addr)
  have m := nativeStepWordEq_FP
    (slotSlice_mem_FP g ((UnaryFn.const 2).add h) h) (fixedNatBits_mem_FP h (UnaryFn.const b))
  have k := nativeStepWordEq_FP
    (slotSlice_mem_FP g ((UnaryFn.const 2).add ((UnaryFn.const 4).mul h)) h) y
  have z := (nativeStepWordEq_FP (stamp_fp h g) (fixedNatBits_mem_FP h (UnaryFn.const 0))).not
  have e : (fun z => endWord (W z))∈FP := Cobham.appendFn_mem_FP (constFn_mem_FP [true])
    ((h.sub (UnaryFn.const 1)).replicate_mem_FP false)
  exact a.and (l.and (t.and (v.and (m.and (k.and (z.and (nativeBinaryLess_FP (stamp_fp h g) e)))))))

theorem number (p : j+w≤r.length) (v : t<2^w) :
    slotSlice r j w=Nat.toBits w t ↔ readNatField r j w=t := by
  have h : (slotSlice r j w).length=w := by rw [slotSlice,List.length_take,List.length_drop];omega
  constructor
  · exact fun k => (congrArg Nat.fromBits k).trans (Nat.fromBits_toBits v)
  intro g
  exact Nat.fromBits_inj_of_length_eq (h.trans (Nat.length_toBits _ _).symm)
    (g.trans (Nat.fromBits_toBits v).symm)

theorem cut (w : ℕ) : Nat.fromBits (endWord w)=2^(w-1) := by
  have f (n : ℕ) : Nat.fromBits (List.replicate n false)=0 := by
    induction n with
    | zero => rfl
    | succ n h => rw [List.replicate_succ,Nat.fromBits,h];simp
  simp [endWord,Nat.fromBits,f]

end
end KnotRoundTrip.Next.Shore.Pivot
