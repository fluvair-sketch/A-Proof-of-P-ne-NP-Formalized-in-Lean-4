import OwnNative
import Complexitylib.Classes.P.Iterate
import Complexitylib.Classes.P.NatCodes

/-! A bounded deterministic control language, separate from the
certificate language. The input is retained as the first component
of the iteration state. The second component stores a finite table
of all writable cells within reach of the polynomial clock. -/
namespace CoastlineQ.Own.ControlLang
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section

abbrev Bits := List Bool
def fuel (h : ℕ) (x : Bits) := x.length^h
def span (h : ℕ) (x : Bits) := x.length + fuel h x + 2
def slots (w : ℕ) := 2*w
def width (w : ℕ) := 5*w + slots w*(w+1) + slots w*2

def address (w i : ℕ) : Writable := if i<w then .work i else .out (i-w)
def layout (w : ℕ) : Bits :=
  (List.range (slots w)).flatMap fun i => keepAddressBits w (address w i)
def blankRow (w : ℕ) := List.replicate (2+5*w) false ++ layout w

def start (w : ℕ) (d z : Bits) :=
  virtualInitPayload w (slots w) (actualMeteredPhaseWord d) d z (blankRow w)

def fetch (w : ℕ) (y : Bits) (i : ℕ) : Bits :=
  slotSlice y (5*w+slots w*(w+1)+2*i) 2

/-- Cap malformed binary fields before taking their values in unary. -/
def headAt (w p : ℕ) (y : Bits) : ℕ :=
  min (Nat.fromBits (slotSlice y (p*w) w)) w

def instruction (w : ℕ) (y : Bits) : Bits :=
  [false,true] ++ y ++ fetch w y (headAt w 3 y) ++ fetch w y (w+headAt w 4 y)

def stopped (w : ℕ) (d y : Bits) :=
  slotSlice y w w = leftPad w (nativeHaltLiteral (rawStepPrefixWidth d) d)

def advance (w : ℕ) (d z y : Bits) :=
  let row := instruction w y
  stepSuccessorPieces w (slots w) row (virtualStepAction w (slots w) (rawStepPrefixWidth d) d z row)

def update (w : ℕ) (d z y : Bits) :=
  if stopped w d y then y else advance w d z y

def boot (h : ℕ) (x : Bits) :=
  pair x ((start (span h x) (pairFst x) (pairSnd x)).take (width (span h x)))

def next (h : ℕ) (s : Bits) :=
  let x := pairFst s
  let w := span h x
  pair x ((update w (pairFst x) (pairSnd x) (pairSnd s)).take (width w))

def result (h : ℕ) (x : Bits) := pairSnd ((next h)^[fuel h x] (boot h x))

/-- A timeout rejects. Outside canonical encodings the same clamped
bit-string algorithm defines a total language, without a promise. -/
def R (h : ℕ) : Language := {x |
  stopped (span h x) (pairFst x) (result h x) ∧
  fetch (span h x) (result h x) (span h x+1) ≠ [false,true]}

variable {W I : Bits → ℕ} {D Z Y : Bits → Bits}

private theorem sizeFP (h : ℕ) : UnaryFn (span h) :=
  ((UnaryFn.length id_mem_FP).add ((UnaryFn.length id_mem_FP).pow_const h)).add (UnaryFn.const 2)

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

private theorem bootFP (h : ℕ) : boot h ∈ FP :=
  mem_FP_pair id_mem_FP (take_mem_FP (startFP (sizeFP h) pairFst_mem_FP pairSnd_mem_FP)
    (widthFP (sizeFP h)))

private theorem nextFP (h : ℕ) : next h ∈ FP :=
  mem_FP_pair pairFst_mem_FP (take_mem_FP
    (updateFP (sizeFP h).lift (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP) (widthFP (sizeFP h).lift))

theorem iteration (h : ℕ) (x : Bits) (j : ℕ) :
    ∃ y, (next h)^[j] (boot h x)=pair x y ∧ y.length ≤ width (span h x) := by
  induction j with
  | zero => exact ⟨_,rfl,List.length_take_le _ _⟩
  | succ j ih =>
    obtain ⟨y,e,_⟩ := ih
    rw [Function.iterate_succ_apply',e]
    simp only [next,pairFst_pair,pairSnd_pair]
    exact ⟨_,rfl,List.length_take_le _ _⟩

theorem resultFP (h : ℕ) : result h ∈ FP := by
  have count : UnaryFn (fuel h) := (UnaryFn.length id_mem_FP).pow_const h
  have size := (((UnaryFn.length id_mem_FP).mul (UnaryFn.const 2)).add (UnaryFn.const 2)).add
    (widthFP (sizeFP h))
  have run := iterate_mem_FP (nextFP h) (bootFP h) count.mem_FP size.mem_FP
    (by
      intro x j _
      obtain ⟨y,e,b⟩ := iteration h x j
      rw [e,pair_length,List.length_replicate,id_eq]
      omega)
  apply mem_FP_of_eq (mem_FP_comp run pairSnd_mem_FP)
  intro x
  simp only [Function.comp_apply,List.length_replicate,result]

theorem mem_P (h : ℕ) : R h ∈ Complexity.P := by
  have endAt := stoppedFP (sizeFP h) pairFst_mem_FP (resultFP h)
  have cell := fetchFP (sizeFP h) (resultFP h) ((sizeFP h).add (UnaryFn.const 1))
  exact FPPred.mem_P (endAt.and (nativeStepWordEq_FP cell (constFn_mem_FP [false,true])).not)

end
end CoastlineQ.Own.ControlLang
#print axioms CoastlineQ.Own.ControlLang.resultFP
#print axioms CoastlineQ.Own.ControlLang.mem_P
