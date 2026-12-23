import OwnControlLang
import OwnExpand

/-! A polynomial-time language on expanded trace queries. Its loop
uses the original virtual input reader and the full writable-cell
snapshot from ControlLang. Time in a frozen snapshot stays frozen. -/
namespace CoastlineQ.Own.TraceEval
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open ControlLang
open scoped Classical
noncomputable section

def packetOf (x : Bits) := pairFst (pairFst x)
def request (x : Bits) := pairSnd (pairFst x)
def short (x : Bits) := 2*(packetOf x).length+3
def room (x : Bits) := (packetOf x).length+x.length+2

def number (r : Bits) (off w bound : ℕ) :=
  min (Nat.fromBits (slotSlice r off w)) bound

def clock (x : Bits) := number (request x) 0 (short x) x.length

def boot (x : Bits) :=
  let w := room x
  let p := packetOf x
  pair x ((start w (pairFst p) (pairSnd p)).take (width w))

def step (s : Bits) :=
  let x := pairFst s
  let w := room x
  let p := packetOf x
  pair x ((update w (pairFst p) (pairSnd p) (pairSnd s)).take (width w))

def run (x : Bits) := pairSnd (step^[clock x] (boot x))

def field (w W i : ℕ) (r : Bits) := leftPad W (slotSlice r (i*w) w)
def fields (w W : ℕ) (r : Bits) :=
  field w W 0 r ++ field w W 1 r ++ field w W 2 r ++ field w W 3 r ++ field w W 4 r

def pick (w W off : ℕ) (r : Bits) :=
  let i := number r (off+1) w W
  if r[off]?.getD false then W+i else i

def matchAt (w W : ℕ) (r y : Bits) :=
  fields w W r = y.take (5*W) ∧
    slotSlice r (7*w+2) 4 =
      fetch W y (pick w W (5*w) r) ++ fetch W y (pick w W (6*w+1) r)

def L : Language := {x | matchAt (short x) (room x) (request x) (run x)}
def R : Language := {x | Expand.page 1 x ∈ L}
theorem padded : {x | Expand.page 1 x ∈ L} = R := rfl

variable {W I : Bits → ℕ} {D Z Y : Bits → Bits}

-- The same variable-width operations as in the fixed-clock control.
-- Here both the iteration count and the allocation depend on the input.
private theorem slotsFP (hw : UnaryFn W) : UnaryFn (fun x => slots (W x)) :=
  (UnaryFn.const 2).mul hw

private theorem widthFP (hw : UnaryFn W) : UnaryFn (fun x => width (W x)) :=
  (((UnaryFn.const 5).mul hw).add ((slotsFP hw).mul (hw.add (UnaryFn.const 1)))).add
    ((slotsFP hw).mul (UnaryFn.const 2))

private theorem addrFP (hw : UnaryFn W) (hi : UnaryFn I) :
    (fun x => keepAddressBits (W x) (address (W x) (I x))) ∈ FP := by
  have low := mem_FP_comp (fixedNatBits_mem_FP hw hi) (Cobham.cons_mem_FP false)
  have high := mem_FP_comp (fixedNatBits_mem_FP hw (hi.sub hw)) (Cobham.cons_mem_FP true)
  apply mem_FP_of_eq ((FPPred.lt hi hw).ite_mem_FP low high)
  intro x
  by_cases lt : I x<W x <;> simp [address,lt,keepAddressBits]

private theorem layoutFP (hw : UnaryFn W) : (fun x => layout (W x)) ∈ FP := by
  have t := flatMap_range_mem_FP (addrFP hw.lift UnaryFn.index) (slotsFP hw).mem_FP
  simpa only [layout,List.length_replicate,pairFst_pair,pairSnd_pair] using t

private theorem startFP (hw : UnaryFn W) (hd : D ∈ FP) (hz : Z ∈ FP) :
    (fun x => start (W x) (D x) (Z x)) ∈ FP := by
  have blank := Cobham.appendFn_mem_FP
    (((UnaryFn.const 2).add ((UnaryFn.const 5).mul hw)).replicate_mem_FP false) (layoutFP hw)
  exact virtualInitPayload_mem_FP hw (slotsFP hw)
    (mem_FP_comp hd actualMeteredPhaseWord_mem_FP) hd hz blank

private theorem fetchFP (hw : UnaryFn W) (hy : Y ∈ FP) (hi : UnaryFn I) :
    (fun x => fetch (W x) (Y x) (I x)) ∈ FP :=
  slotSlice_mem_FP hy ((((UnaryFn.const 5).mul hw).add
    ((slotsFP hw).mul (hw.add (UnaryFn.const 1)))).add ((UnaryFn.const 2).mul hi)) (UnaryFn.const 2)

private theorem headFP (hw : UnaryFn W) (hy : Y ∈ FP) (p : ℕ) :
    UnaryFn (fun x => headAt (W x) p (Y x)) := by
  have s := slotSlice_mem_FP hy ((UnaryFn.const p).mul hw) hw
  have cap := UnaryFn.fromBitsLE_min (mem_FP_comp s reverse_mem_FP) hw
  exact cap.of_eq (fun x => by simp [Nat.fromBitsLE,headAt])

private theorem stoppedFP (hw : UnaryFn W) (hd : D ∈ FP) (hy : Y ∈ FP) :
    FPPred (fun x => stopped (W x) (D x) (Y x)) :=
  nativeStepWordEq_FP (slotSlice_mem_FP hy hw hw)
    (leftPad_mem_FP hw (nativeHaltLiteral_mem_FP (rawStepPrefixWidth_unary hd) hd))

private theorem updateFP (hw : UnaryFn W) (hd : D ∈ FP) (hz : Z ∈ FP) (hy : Y ∈ FP) :
    (fun x => update (W x) (D x) (Z x) (Y x)) ∈ FP := by
  have row : (fun x => instruction (W x) (Y x)) ∈ FP :=
    Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
      (Cobham.appendFn_mem_FP (constFn_mem_FP _) hy) (fetchFP hw hy (headFP hw hy 3)))
      (fetchFP hw hy (hw.add (headFP hw hy 4)))
  have act := virtualStepAction_mem_FP hw (slotsFP hw) (rawStepPrefixWidth_unary hd) hd hz row
  exact (stoppedFP hw hd hy).ite_mem_FP hy (stepSuccessorPieces_mem_FP hw (slotsFP hw) row act)


private theorem numFP (hy : Y ∈ FP) (hi : UnaryFn I) (hw : UnaryFn W)
    {U : Bits → ℕ} (hu : UnaryFn U) :
    UnaryFn (fun x => number (Y x) (I x) (W x) (U x)) := by
  have s := slotSlice_mem_FP hy hi hw
  have cap := UnaryFn.fromBitsLE_min (mem_FP_comp s reverse_mem_FP) hu
  exact cap.of_eq (fun x => by simp [Nat.fromBitsLE,number])

private theorem packetFP : packetOf ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
private theorem requestFP : request ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
private theorem shortFP : UnaryFn short :=
  ((UnaryFn.const 2).mul (UnaryFn.length packetFP)).add (UnaryFn.const 3)
private theorem roomFP : UnaryFn room :=
  ((UnaryFn.length packetFP).add (UnaryFn.length id_mem_FP)).add (UnaryFn.const 2)
private theorem clockFP : UnaryFn clock :=
  numFP requestFP (UnaryFn.const 0) shortFP (UnaryFn.length id_mem_FP)

private theorem bootFP : boot ∈ FP :=
  mem_FP_pair id_mem_FP (take_mem_FP (startFP roomFP (mem_FP_comp packetFP pairFst_mem_FP)
    (mem_FP_comp packetFP pairSnd_mem_FP)) (widthFP roomFP))

private theorem stepFP : step ∈ FP := by
  have p := mem_FP_comp pairFst_mem_FP packetFP
  have d := mem_FP_comp p pairFst_mem_FP
  have z := mem_FP_comp p pairSnd_mem_FP
  exact mem_FP_pair pairFst_mem_FP (take_mem_FP
    (updateFP roomFP.lift d z pairSnd_mem_FP) (widthFP roomFP.lift))

theorem iteration (x : Bits) (j : ℕ) :
    ∃ y, step^[j] (boot x)=pair x y ∧ y.length ≤ width (room x) := by
  induction j with
  | zero => exact ⟨_,rfl,List.length_take_le _ _⟩
  | succ j ih =>
    obtain ⟨y,e,_⟩ := ih
    rw [Function.iterate_succ_apply',e]
    simp only [step,pairFst_pair,pairSnd_pair]
    exact ⟨_,rfl,List.length_take_le _ _⟩

theorem runFP : run ∈ FP := by
  have size := (((UnaryFn.length id_mem_FP).mul (UnaryFn.const 2)).add (UnaryFn.const 2)).add
    (widthFP roomFP)
  have loop := iterate_mem_FP stepFP bootFP clockFP.mem_FP size.mem_FP
    (by
      intro x j _
      obtain ⟨y,e,b⟩ := iteration x j
      rw [e,pair_length,List.length_replicate,id_eq]
      omega)
  apply mem_FP_of_eq (mem_FP_comp loop pairSnd_mem_FP)
  intro x
  simp only [Function.comp_apply,List.length_replicate,run]

private theorem fieldsFP : (fun x => fields (short x) (room x) (request x)) ∈ FP := by
  have q (i : ℕ) := leftPad_mem_FP roomFP
    (slotSlice_mem_FP requestFP ((UnaryFn.const i).mul shortFP) shortFP)
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (q 0) (q 1)) (q 2)) (q 3)) (q 4)

private theorem pickFP (hi : UnaryFn I) :
    UnaryFn (fun x => pick (short x) (room x) (I x) (request x)) := by
  have loc := numFP requestFP (hi.add (UnaryFn.const 1)) shortFP roomFP
  exact (roomFP.add loc).ite (FPPred.getBit requestFP hi) loc

theorem mem_P : L ∈ Complexity.P := by
  have a := nativeStepWordEq_FP fieldsFP
    (take_mem_FP runFP ((UnaryFn.const 5).mul roomFP))
  have u := fetchFP roomFP runFP (pickFP ((UnaryFn.const 5).mul shortFP))
  have v := fetchFP roomFP runFP (pickFP (((UnaryFn.const 6).mul shortFP).add (UnaryFn.const 1)))
  have old := slotSlice_mem_FP requestFP
    (((UnaryFn.const 7).mul shortFP).add (UnaryFn.const 2)) (UnaryFn.const 4)
  exact FPPred.mem_P (a.and (nativeStepWordEq_FP old (Cobham.appendFn_mem_FP u v)))

end
end CoastlineQ.Own.TraceEval
#print axioms CoastlineQ.Own.TraceEval.runFP
#print axioms CoastlineQ.Own.TraceEval.mem_P
