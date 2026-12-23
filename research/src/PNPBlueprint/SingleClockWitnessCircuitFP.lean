import Complexitylib.Circuits.Encoding.Defs
import Complexitylib.Classes.P.StringAccess
import Complexitylib.Classes.P.Iterate
import Complexitylib.Classes.P.Pairing
import Complexitylib.Classes.P.BoundedQuant
import Complexitylib.Classes.P

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.CircuitCode

/-- Work string is exactly pair(remaining canonical gate stream, memo
wire bits). Unary indices are genuine parsed bits, not oracle references. -/
def gateHeaderTail (z : List Bool) : List Bool := (pairFst z).drop 3
def gateLeftIndex (z : List Bool) : Nat := ((gateHeaderTail z).takeWhile id).length
def gateSecondField (z : List Bool) : List Bool := (gateHeaderTail z).drop (gateLeftIndex z+1)
def gateRightIndex (z : List Bool) : Nat := ((gateSecondField z).takeWhile id).length
def gateResidual (z : List Bool) : List Bool := (gateSecondField z).drop (gateRightIndex z+1)
def gateFlag (z : List Bool) (n : Nat) : Bool := (pairFst z)[n]?.getD false

def rawGateFromBitsValue (z : List Bool) : Bool :=
  let u := (gateFlag z 1).xor ((pairSnd z)[gateLeftIndex z]?.getD false)
  let v := (gateFlag z 2).xor ((pairSnd z)[gateRightIndex z]?.getD false)
  if gateFlag z 0 then u && v else u || v

def streamGateStep (z : List Bool) : List Bool :=
  if (pairFst z).isEmpty then pair [] (pairSnd z)
  else pair (gateResidual z) (pairSnd z ++ [rawGateFromBitsValue z])

private theorem leadingTrue_natCode (n : Nat) (rest : List Bool) :
    ((NatCode.encode n ++ rest).takeWhile id).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [NatCode.encode,List.replicate_succ] at ih ⊢

private theorem drop_natCode (n : Nat) (rest : List Bool) :
    (NatCode.encode n ++ rest).drop (n+1) = rest := by
  have h : (NatCode.encode n).length = n+1 := by simp [NatCode.encode]
  rw [← h,List.drop_left]

/-- The executable total one-gate step agrees with the stock gate operation
on every canonical gate and arbitrary remaining suffix. -/
theorem streamGateStep_encode (g : RawGate) (rest wires : List Bool) :
    streamGateStep (pair (g.encode++rest) wires) =
      pair rest (wires++[g.eval (wires[g.input₀]?.getD false)
        (wires[g.input₁]?.getD false)]) := by
  let z := pair (g.encode++rest) wires
  have htail : gateHeaderTail z = NatCode.encode g.input₀ ++ (NatCode.encode g.input₁ ++ rest) := by
    simp only [z,gateHeaderTail,pairFst_pair,RawGate.encode,List.append_assoc]
    rfl
  have hleft : gateLeftIndex z = g.input₀ := by
    rw [gateLeftIndex,htail,leadingTrue_natCode]
  have hsecond : gateSecondField z = NatCode.encode g.input₁ ++ rest := by
    rw [gateSecondField,htail,hleft,drop_natCode]
  have hright : gateRightIndex z = g.input₁ := by
    rw [gateRightIndex,hsecond,leadingTrue_natCode]
  have hrest : gateResidual z = rest := by rw [gateResidual,hsecond,hright,drop_natCode]
  have hf0 : gateFlag z 0 = g.opBit := by simp [z,gateFlag,RawGate.encode]
  have hf1 : gateFlag z 1 = g.negated₀ := by simp [z,gateFlag,RawGate.encode]
  have hf2 : gateFlag z 2 = g.negated₁ := by simp [z,gateFlag,RawGate.encode]
  have hg : rawGateFromBitsValue z = g.eval (wires[g.input₀]?.getD false)
      (wires[g.input₁]?.getD false) := by
    rw [rawGateFromBitsValue,hf0,hf1,hf2,hleft,hright,show pairSnd z = wires by simp [z]]
    cases h : g.op <;> simp [RawGate.opBit,RawGate.eval,h]
  have hn : (pairFst z).isEmpty = false := by simp [z,RawGate.encode]
  have hws : pairSnd z = wires := by simp [z]
  change streamGateStep z = _
  simp [streamGateStep,hn,hws,hrest,hg]

private theorem gateBitFPPred (n : Nat) : FPPred (fun z => gateFlag z n = true) :=
  FPPred.getBit pairFst_mem_FP (UnaryFn.const n)

private theorem xorFPPred {f g : List Bool → Bool} (hf : FPPred (fun z => f z = true))
    (hg : FPPred (fun z => g z = true)) :
    FPPred (fun z => (f z).xor (g z) = true) := by
  apply ((hf.and hg.not).or (hf.not.and hg)).of_iff
  intro z
  cases f z <;> cases g z <;> decide

theorem streamGateStep_mem_FP : streamGateStep ∈ FP := by
  have ha : gateHeaderTail ∈ FP := drop_mem_FP pairFst_mem_FP (UnaryFn.const 3)
  have hl : UnaryFn gateLeftIndex := UnaryFn.leadingTrueLength ha
  have hb : gateSecondField ∈ FP := drop_mem_FP ha (hl.add (UnaryFn.const 1))
  have hr : UnaryFn gateRightIndex := UnaryFn.leadingTrueLength hb
  have hc : gateResidual ∈ FP := drop_mem_FP hb (hr.add (UnaryFn.const 1))
  have hU := xorFPPred (gateBitFPPred 1) (FPPred.getBit pairSnd_mem_FP hl)
  have hV := xorFPPred (gateBitFPPred 2) (FPPred.getBit pairSnd_mem_FP hr)
  have hv : FPPred (fun z => rawGateFromBitsValue z = true) := by
    apply (((gateBitFPPred 0).and (hU.and hV)).or
      ((gateBitFPPred 0).not.and (hU.or hV))).of_iff
    intro z
    unfold rawGateFromBitsValue
    cases gateFlag z 0 <;>
      cases (gateFlag z 1).xor ((pairSnd z)[gateLeftIndex z]?.getD false) <;>
      cases (gateFlag z 2).xor ((pairSnd z)[gateRightIndex z]?.getD false) <;> decide
  have hflag : (fun z => [rawGateFromBitsValue z]) ∈ FP := by
    apply mem_FP_of_eq hv.flag_mem_FP
    intro z
    cases rawGateFromBitsValue z <;> rfl
  have he : FPPred (fun z => (pairFst z).isEmpty = true) :=
    (FPPred.eq (UnaryFn.length pairFst_mem_FP) (UnaryFn.const 0)).of_iff
      fun z => by cases pairFst z <;> simp
  exact he.ite_mem_FP (mem_FP_pair (constFn_mem_FP []) pairSnd_mem_FP)
    (mem_FP_pair hc (Cobham.appendFn_mem_FP pairSnd_mem_FP hflag))

#print axioms streamGateStep_encode
#print axioms streamGateStep_mem_FP


/-- Number of gate rounds comes from the physical unary prefix of the
candidate code, hence always at most the input length. -/
def streamGateCount (z : List Bool) : Nat := ((pairFst z).takeWhile id).length
def streamInit (z : List Bool) : List Bool :=
  pair ((pairFst z).drop (streamGateCount z+1)) (pairSnd z)
def streamRuler (z : List Bool) : List Bool := List.replicate (streamGateCount z) true

def streamGateMemo (z : List Bool) : List Bool :=
  (streamGateStep^[streamGateCount z]) (streamInit z)

private theorem streamGateStep_growth (u w : List Bool) :
    (streamGateStep (pair u w)).length ≤ (pair u w).length+1 := by
  cases u with
  | nil => simp [streamGateStep,pair_length]
  | cons a u =>
    have hdrop : (gateResidual (pair (a::u) w)).length ≤ (a::u).length := by
      unfold gateResidual gateSecondField gateHeaderTail
      simp only [pairFst_pair]
      rw [List.drop_drop,List.drop_drop]
      rw [List.length_drop]
      exact Nat.sub_le _ _
    change _ ≤ u.length+1 at hdrop
    simp [streamGateStep,pair_length]
    omega

private theorem streamGateStep_isPair (z : List Bool) :
    ∃ u w, streamGateStep z = pair u w := by
  unfold streamGateStep
  split <;> exact ⟨_,_,rfl⟩

private theorem streamGateOrbit_isPair (z : List Bool) (n : Nat) :
    ∃ u w, (streamGateStep^[n]) (streamInit z) = pair u w := by
  cases n with
  | zero => exact ⟨_,_,rfl⟩
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact streamGateStep_isPair _

theorem streamGateMemo_mem_FP : streamGateMemo ∈ FP := by
  have hc : UnaryFn streamGateCount := UnaryFn.leadingTrueLength pairFst_mem_FP
  have hinit : streamInit ∈ FP :=
    mem_FP_pair (drop_mem_FP pairFst_mem_FP (hc.add (UnaryFn.const 1))) pairSnd_mem_FP
  have h := iterate_mem_FP_of_step_le streamGateStep_mem_FP hinit hc.mem_FP 1 (by
    intro z n hn
    rw [Function.iterate_succ_apply']
    obtain ⟨u,w,hw⟩ := streamGateOrbit_isPair z n
    rw [hw]
    exact streamGateStep_growth u w)
  change (fun z => (streamGateStep^[streamGateCount z]) (streamInit z)) ∈ FP
  simpa only [List.length_replicate] using h

/-- Exact old-memo extension on every canonical stock gate stream.
Default false is immaterial on topologically well-formed circuits. -/
def streamMemoValues : RawCircuit → List Bool → List Bool
  | [], wires => wires
  | g::gs,wires =>
    streamMemoValues gs (wires++[g.eval (wires[g.input₀]?.getD false)
      (wires[g.input₁]?.getD false)])

theorem streamGateMemo_encode (c : RawCircuit) (input : List Bool) :
    streamGateMemo (pair c.encode input) = pair [] (streamMemoValues c input) := by
  have hl : streamGateCount (pair c.encode input) = c.length := by
    simp only [streamGateCount,pairFst_pair,RawCircuit.encode,leadingTrue_natCode]
  have hi : streamInit (pair c.encode input) = pair (c.flatMap RawGate.encode) input := by
    rw [streamInit,hl,pairFst_pair,pairSnd_pair,RawCircuit.encode,drop_natCode]
  unfold streamGateMemo
  rw [hl,hi]
  clear hl hi
  induction c generalizing input with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.length_cons,List.flatMap_cons]
    rw [Function.iterate_succ_apply,streamGateStep_encode]
    exact ih _

/-- The stock evaluator's success semantics, not an ad hoc gate bound. -/
theorem streamMemoValues_eq_of_success (c : RawCircuit) (w : List Bool) (out : Array Bool)
    (h : c.evalAux? w.toArray = some out) :
    (streamMemoValues c w).toArray = out := by
  induction c generalizing w with
  | nil => simpa [RawCircuit.evalAux?,streamMemoValues] using h
  | cons g gs ih =>
    unfold RawCircuit.evalAux? at h
    cases hl : w[g.input₀]? with
    | none => simp [List.getElem?_toArray,hl] at h
    | some l =>
      cases hr : w[g.input₁]? with
      | none => simp [List.getElem?_toArray,hl,hr] at h
      | some r =>
        simp only [List.getElem?_toArray,hl,hr] at h
        simp only [streamMemoValues,hl,hr,Option.getD_some]
        apply ih
        have he : (w++[g.eval l r]).toArray = w.toArray.push (g.eval l r) := by
          simpa using (congrArg List.toArray (@Array.toList_push Bool w.toArray (g.eval l r))).symm
        rw [he]
        simpa [Bind.bind,Option.bind] using h

#print axioms streamGateMemo_mem_FP
#print axioms streamGateMemo_encode
#print axioms streamMemoValues_eq_of_success


theorem streamMemoValues_length (gates : RawCircuit) (wires : List Bool) :
    (streamMemoValues gates wires).length = wires.length + gates.length := by
  induction gates generalizing wires with
  | nil => simp [streamMemoValues]
  | cons g gs ih =>
    simp [streamMemoValues,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def streamCircuitBit (z : List Bool) : Bool :=
  let w := pairSnd (streamGateMemo z)
  w[w.length-1]?.getD false

/-- A genuine fixed multitape FP evaluator (no arbitrary Boolean oracle).
The external input is the actual encoded pair of candidate circuit and
primary input bits. The canonical-valid interpretation is proved below. -/
theorem streamCircuitBit_mem_FP : (fun z => [streamCircuitBit z]) ∈ FP := by
  have h : (fun z => pairSnd (streamGateMemo z)) ∈ FP := mem_FP_comp streamGateMemo_mem_FP pairSnd_mem_FP
  exact getBit_mem_FP h ((UnaryFn.length h).sub (UnaryFn.const 1))

theorem streamCircuitBit_of_eval (c : RawCircuit) (input : List Bool) (bit : Bool)
    (h : c.eval? input = some bit) : streamCircuitBit (pair c.encode input) = bit := by
  unfold RawCircuit.eval? at h
  cases he : c.isEmpty
  · cases hv : c.evalAux? input.toArray with
    | none => simp [he,hv,Bind.bind,Option.bind] at h
    | some mem =>
      have hw := streamMemoValues_eq_of_success c input mem hv
      have hlen := streamMemoValues_length c input
      simp only [he,Bool.false_eq_true,ite_false,hv,Bind.bind,Option.bind] at h
      rw [streamCircuitBit,streamGateMemo_encode,pairSnd_pair,hlen]
      have h' : (streamMemoValues c input)[input.length + c.length - 1]? = some bit := by
        rw [← List.getElem?_toArray,hw]
        exact h
      simp [h']
  · simp [he] at h

#print axioms streamCircuitBit_mem_FP
#print axioms streamCircuitBit_of_eval


/-- Every raw gate consumes its three flag bits, two genuine unary
terminators, and only references the memo data already written. -/
def checkedGatePre (z : List Bool) : Prop :=
  3 ≤ (pairFst z).length ∧
  gateLeftIndex z < (gateHeaderTail z).length ∧
  gateRightIndex z < (gateSecondField z).length ∧
  gateLeftIndex z < (pairSnd z).length ∧
  gateRightIndex z < (pairSnd z).length

instance (z : List Bool) : Decidable (checkedGatePre z) := by
  unfold checkedGatePre
  infer_instance

def checkedGateStep (z : List Bool) : List Bool :=
  if checkedGatePre z then streamGateStep z else []

private theorem terminatedUnary_reconstruction (raw : List Bool)
    (h : (raw.takeWhile id).length < raw.length) :
    raw = NatCode.encode (raw.takeWhile id).length ++ raw.drop ((raw.takeWhile id).length+1) := by
  induction raw with
  | nil => simp at h
  | cons b raw ih =>
    cases b
    · rfl
    · have hl : ((true::raw).takeWhile id).length = (raw.takeWhile id).length+1 := by simp
      rw [hl]
      have hh : (raw.takeWhile id).length < raw.length := by rw [hl] at h; simpa using h
      have hp := ih hh
      change true :: raw =
        NatCode.encode ((raw.takeWhile id).length + 1) ++ raw.drop ((raw.takeWhile id).length+1)
      rw [NatCode.encode,List.replicate_succ,List.cons_append,List.cons_append]
      exact congrArg (true :: ·) hp

private theorem terminatedUnary_count (n : Nat) (rest : List Bool) :
    ((NatCode.encode n ++ rest).takeWhile id).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [NatCode.encode,List.replicate_succ] at ih ⊢

private theorem terminatedUnary_drop (n : Nat) (rest : List Bool) :
    (NatCode.encode n ++ rest).drop (n+1) = rest := by
  have h : (NatCode.encode n).length = n+1 := by simp [NatCode.encode]
  rw [← h,List.drop_left]

theorem checkedGatePre_mem (z : List Bool) :
    checkedGatePre z → pairFst z ≠ [] := by
  intro h hz
  have hh := h.1
  rw [hz] at hh
  simp at hh

private theorem gatePreFP : FPPred checkedGatePre := by
  have ha : gateHeaderTail ∈ FP := drop_mem_FP pairFst_mem_FP (UnaryFn.const 3)
  have hl : UnaryFn gateLeftIndex := UnaryFn.leadingTrueLength ha
  have hb : gateSecondField ∈ FP := drop_mem_FP ha (hl.add (UnaryFn.const 1))
  have hr : UnaryFn gateRightIndex := UnaryFn.leadingTrueLength hb
  exact (FPPred.le (UnaryFn.const 3) (UnaryFn.length pairFst_mem_FP)).and
    ((FPPred.lt hl (UnaryFn.length ha)).and
      ((FPPred.lt hr (UnaryFn.length hb)).and
        ((FPPred.lt hl (UnaryFn.length pairSnd_mem_FP)).and
          (FPPred.lt hr (UnaryFn.length pairSnd_mem_FP)))))

theorem checkedGateStep_mem_FP : checkedGateStep ∈ FP :=
  gatePreFP.ite_mem_FP streamGateStep_mem_FP (constFn_mem_FP [])

theorem checkedGateStep_nil : checkedGateStep [] = [] := rfl

theorem checkedGatePre_decompose {raw wires : List Bool}
    (h : checkedGatePre (pair raw wires)) :
    ∃ g : RawGate, ∃ tail : List Bool,
      raw = g.encode ++ tail ∧ g.input₀ < wires.length ∧ g.input₁ < wires.length := by
  have h3 := h.1
  rw [pairFst_pair] at h3
  rcases raw with _|⟨op,raw⟩
  · simp at h3
  rcases raw with _|⟨neg₀,raw⟩
  · simp at h3
  rcases raw with _|⟨neg₁,raw⟩
  · simp at h3
  let z := pair (op::neg₀::neg₁::raw) wires
  have ht : gateHeaderTail z = raw := by simp [z,gateHeaderTail]
  have hl : gateLeftIndex z = (raw.takeWhile id).length := by rw [gateLeftIndex,ht]
  have h2 : gateSecondField z = raw.drop (gateLeftIndex z+1) := by rw [gateSecondField,ht]
  let g : RawGate :=
    ⟨RawGate.opOfBit op,gateLeftIndex z,gateRightIndex z,neg₀,neg₁⟩
  let t := gateResidual z
  have h₁ := terminatedUnary_reconstruction raw (by
    have p := h.2.1
    change gateLeftIndex z < (gateHeaderTail z).length at p
    rw [hl,ht] at p
    exact p)
  have h₂ := terminatedUnary_reconstruction (gateSecondField z) h.2.2.1
  have h₁' : raw = NatCode.encode (gateLeftIndex z) ++ gateSecondField z := by
    rw [h2,hl]
    exact h₁
  have h₂' : gateSecondField z = NatCode.encode (gateRightIndex z) ++ t := h₂
  have hop : g.opBit = op := by cases op <;> rfl
  have hwL : gateLeftIndex z < wires.length := by
    have p := h.2.2.2.1
    rwa [pairSnd_pair] at p
  have hwR : gateRightIndex z < wires.length := by
    have p := h.2.2.2.2
    rwa [pairSnd_pair] at p
  refine ⟨g,t,?_,hwL,hwR⟩
  simp only [RawGate.encode,hop,g]
  rw [h₁',h₂']
  simp [List.append_assoc]

theorem checkedGateStep_encode (g : RawGate) (rest wires : List Bool)
    (hL : g.input₀ < wires.length) (hR : g.input₁ < wires.length) :
    checkedGateStep (pair (g.encode++rest) wires) =
      pair rest (wires ++ [g.eval (wires[g.input₀]?.getD false)
        (wires[g.input₁]?.getD false)]) := by
  let z := pair (g.encode++rest) wires
  have ht : gateHeaderTail z = NatCode.encode g.input₀ ++ (NatCode.encode g.input₁ ++ rest) := by
    simp only [z,gateHeaderTail,pairFst_pair,RawGate.encode,List.append_assoc]
    rfl
  have hl : gateLeftIndex z = g.input₀ := by rw [gateLeftIndex,ht,terminatedUnary_count]
  have h2 : gateSecondField z = NatCode.encode g.input₁ ++ rest := by
    rw [gateSecondField,ht,hl,terminatedUnary_drop]
  have hr : gateRightIndex z = g.input₁ := by rw [gateRightIndex,h2,terminatedUnary_count]
  have h : checkedGatePre z := by
    unfold checkedGatePre
    have h1len : (NatCode.encode g.input₀).length = g.input₀+1 := by simp [NatCode.encode]
    have h2len : (NatCode.encode g.input₁).length = g.input₁+1 := by simp [NatCode.encode]
    rw [ht,hl,h2,hr,show pairFst z = g.encode++rest by simp [z],show pairSnd z = wires by simp [z]]
    simp only [List.length_append,RawGate.encode,List.length_cons,List.length_nil,h1len,h2len]
    omega
  exact (if_pos h).trans (streamGateStep_encode g rest wires)

#print axioms checkedGateStep_mem_FP
#print axioms checkedGatePre_decompose
#print axioms checkedGateStep_encode


/-- Empty is an absorbing syntax-error state, disjoint from the stock
pair codec. Each accepted step appends a single memo wire. -/
private theorem checkedGateOrbit_growth (z : List Bool) (n : Nat) :
    ((checkedGateStep^[n+1]) (streamInit z)).length ≤
      ((checkedGateStep^[n]) (streamInit z)).length+1 := by
  have hPair : ∀ m, (checkedGateStep^[m]) (streamInit z) = [] ∨
      ∃ u w, (checkedGateStep^[m]) (streamInit z) = pair u w := by
    intro m
    cases m with
    | zero => exact Or.inr ⟨_,_,rfl⟩
    | succ m =>
      rw [Function.iterate_succ_apply']
      unfold checkedGateStep
      split
      · exact Or.inr (streamGateStep_isPair _)
      · exact Or.inl rfl
  rw [Function.iterate_succ_apply']
  rcases hPair n with h | ⟨u,w,h⟩
  · rw [h,checkedGateStep_nil]; simp
  · rw [h]
    unfold checkedGateStep
    split
    · exact streamGateStep_growth u w
    · simp

def checkedGateMemo (z : List Bool) : List Bool :=
  (checkedGateStep^[streamGateCount z]) (streamInit z)

theorem checkedGateMemo_mem_FP : checkedGateMemo ∈ FP := by
  have hcount : UnaryFn streamGateCount := UnaryFn.leadingTrueLength pairFst_mem_FP
  have hinit : streamInit ∈ FP :=
    mem_FP_pair (drop_mem_FP pairFst_mem_FP (hcount.add (UnaryFn.const 1))) pairSnd_mem_FP
  have h := iterate_mem_FP_of_step_le checkedGateStep_mem_FP hinit hcount.mem_FP 1
    (fun z n _ => checkedGateOrbit_growth z n)
  change (fun z => (checkedGateStep^[streamGateCount z]) (streamInit z)) ∈ FP
  simpa only [List.length_replicate] using h

private theorem checked_orbit_empty (n : Nat) : (checkedGateStep^[n]) ([] : List Bool) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,checkedGateStep_nil,ih]

/-- If the physical memo reaches an exhausted gate stream, every accepted
transition was an actual gate and had both inputs already defined.
The declared count is exact, not an assumed external value. -/
theorem checkedOrbit_canonical {n : Nat} {raw wires out : List Bool}
    (h : (checkedGateStep^[n]) (pair raw wires) = pair [] out) :
    ∃ c : RawCircuit, c.length = n ∧ raw = c.flatMap RawGate.encode ∧
      c.evalAux? wires.toArray = some out.toArray := by
  induction n generalizing raw wires with
  | zero =>
    have hraw := congrArg pairFst h
    have hw := congrArg pairSnd h
    simp only [Function.iterate_zero_apply,pairFst_pair,pairSnd_pair] at hraw hw
    exact ⟨[],rfl,hraw,by simp [RawCircuit.evalAux?,hw]⟩
  | succ n ih =>
    by_cases hp : checkedGatePre (pair raw wires)
    · obtain ⟨g,tail,hraw,hl,hr⟩ := checkedGatePre_decompose hp
      rw [hraw,Function.iterate_succ_apply,checkedGateStep_encode g tail wires hl hr] at h
      obtain ⟨c,hc,ht,he⟩ := ih h
      refine ⟨g::c,by simp [hc],by simpa [ht] using hraw,?_⟩
      have hpush : (wires++[g.eval (wires[g.input₀]?.getD false)
          (wires[g.input₁]?.getD false)]).toArray =
          wires.toArray.push (g.eval (wires[g.input₀]?.getD false)
            (wires[g.input₁]?.getD false)) := by
        simpa using (congrArg List.toArray (@Array.toList_push Bool wires.toArray _)).symm
      simp only [RawCircuit.evalAux?,List.getElem?_toArray,
        List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr,Bind.bind,Option.bind]
      rw [hpush] at he
      simpa [List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr] using he
    · rw [Function.iterate_succ_apply,checkedGateStep,if_neg hp,checked_orbit_empty] at h
      have q := congrArg List.length h
      simp [pair_length] at q
      omega

#print axioms checkedGateMemo_mem_FP
#print axioms checkedOrbit_canonical

def checkedCircuitInnerValid (z : List Bool) : Prop :=
  0 < streamGateCount z ∧
  streamGateCount z < (pairFst z).length ∧
  0 < (checkedGateMemo z).length ∧
  (pairFst (checkedGateMemo z)).length = 0

instance (z : List Bool) : Decidable (checkedCircuitInnerValid z) := by
  unfold checkedCircuitInnerValid
  infer_instance

theorem checkedCircuitInnerValid_FP : FPPred checkedCircuitInnerValid := by
  have hc : UnaryFn streamGateCount := UnaryFn.leadingTrueLength pairFst_mem_FP
  have hrest : (fun z => pairFst (checkedGateMemo z)) ∈ FP :=
    mem_FP_comp checkedGateMemo_mem_FP pairFst_mem_FP
  exact (FPPred.lt (UnaryFn.const 0) hc).and
    ((FPPred.lt hc (UnaryFn.length pairFst_mem_FP)).and
      ((FPPred.lt (UnaryFn.const 0) (UnaryFn.length checkedGateMemo_mem_FP)).and
        (FPPred.eq (UnaryFn.length hrest) (UnaryFn.const 0))))

def checkedCircuitInnerResult (z : List Bool) : List Bool :=
  if checkedCircuitInnerValid z then [streamCircuitBit z] else []

theorem checkedCircuitInnerResult_mem_FP : checkedCircuitInnerResult ∈ FP :=
  checkedCircuitInnerValid_FP.ite_mem_FP streamCircuitBit_mem_FP (constFn_mem_FP [])

#print axioms checkedCircuitInnerResult_mem_FP



private theorem checkedOrbit_pair_or_empty (z : List Bool) (n : Nat) :
    (checkedGateStep^[n]) (streamInit z) = [] ∨
      ∃ raw wires, (checkedGateStep^[n]) (streamInit z) = pair raw wires := by
  cases n with
  | zero => exact Or.inr ⟨_,_,rfl⟩
  | succ n =>
    rw [Function.iterate_succ_apply']
    unfold checkedGateStep
    split
    · exact Or.inr (streamGateStep_isPair _)
    · exact Or.inl rfl

/-- Completeness of the guarded orbit on valid raw gate lists. -/
theorem checkedOrbit_of_evalAux (c : RawCircuit) (w : List Bool) (out : Array Bool)
    (h : c.evalAux? w.toArray = some out) :
    (checkedGateStep^[c.length]) (pair (c.flatMap RawGate.encode) w) =
      pair [] out.toList := by
  induction c generalizing w with
  | nil =>
    have he : w.toArray = out := by simpa [RawCircuit.evalAux?] using h
    rw [← he]
    simp
  | cons g gs ih =>
    unfold RawCircuit.evalAux? at h
    cases hl : w[g.input₀]? with
    | none => simp [List.getElem?_toArray,hl,Bind.bind,Option.bind] at h
    | some l =>
      cases hr : w[g.input₁]? with
      | none => simp [List.getElem?_toArray,hl,hr,Bind.bind,Option.bind] at h
      | some r =>
        have hlt : g.input₀ < w.length := (List.getElem?_eq_some_iff.mp hl).choose
        have hrt : g.input₁ < w.length := (List.getElem?_eq_some_iff.mp hr).choose
        have he : (w++[g.eval l r]).toArray = w.toArray.push (g.eval l r) := by
          simpa using (congrArg List.toArray (@Array.toList_push Bool w.toArray (g.eval l r))).symm
        have hs : RawCircuit.evalAux? gs (w++[g.eval l r]).toArray = some out := by
          rw [he]
          simpa only [List.getElem?_toArray,hl,hr,Bind.bind,Option.bind] using h
        rw [List.length_cons,List.flatMap_cons,Function.iterate_succ_apply,
          checkedGateStep_encode g _ _ hlt hrt,hl,hr]
        exact ih _ hs

private theorem streamInit_encode (c : RawCircuit) (input : List Bool) :
    streamInit (pair c.encode input) = pair (c.flatMap RawGate.encode) input := by
  have hc : streamGateCount (pair c.encode input) = c.length := by
    simp only [streamGateCount,pairFst_pair,RawCircuit.encode,terminatedUnary_count]
  rw [streamInit,hc,pairFst_pair,pairSnd_pair,RawCircuit.encode,terminatedUnary_drop]

private theorem checkedGateMemo_encode (c : RawCircuit) (input : List Bool) (mem : Array Bool)
    (h : c.evalAux? input.toArray = some mem) :
    checkedGateMemo (pair c.encode input) = pair [] mem.toList := by
  have hc : streamGateCount (pair c.encode input) = c.length := by
    simp only [streamGateCount,pairFst_pair,RawCircuit.encode,terminatedUnary_count]
  rw [checkedGateMemo,hc,streamInit_encode]
  exact checkedOrbit_of_evalAux c input mem h

theorem checkedInner_complete (c : RawCircuit) (input : List Bool) (bit : Bool)
    (h : c.eval? input = some bit) : checkedCircuitInnerResult (pair c.encode input) = [bit] := by
  have hv : ∃ mem, c.evalAux? input.toArray = some mem := by
    unfold RawCircuit.eval? at h
    cases he : c.isEmpty <;> cases hh : c.evalAux? input.toArray <;> simp [he,hh,Bind.bind,Option.bind] at h ⊢
  obtain ⟨mem,hmem⟩ := hv
  have hn : 0 < c.length := by
    cases c with
    | nil => simp [RawCircuit.eval?] at h
    | cons a as => simp
  have hc : streamGateCount (pair c.encode input) = c.length := by
    simp only [streamGateCount,pairFst_pair,RawCircuit.encode,terminatedUnary_count]
  have hraw : c.length < c.encode.length := by
    simp [RawCircuit.encode,NatCode.encode]
  have hb : checkedCircuitInnerValid (pair c.encode input) := by
    unfold checkedCircuitInnerValid
    rw [hc,pairFst_pair,checkedGateMemo_encode c input mem hmem,pairFst_pair]
    exact ⟨hn,hraw,by simp [pair_length],rfl⟩
  rw [checkedCircuitInnerResult,if_pos hb,streamCircuitBit_of_eval c input bit h]

theorem checkedInner_sound (raw input : List Bool) (bit : Bool)
    (h : checkedCircuitInnerResult (pair raw input) = [bit]) :
    ∃ c : RawCircuit, raw = c.encode ∧ c.eval? input = some bit := by
  have hv : checkedCircuitInnerValid (pair raw input) := by
    by_contra hn
    simp [checkedCircuitInnerResult,hn] at h
  rcases hv with ⟨hn,hterm,hmem,hend⟩
  let z := pair raw input
  let n := streamGateCount z
  have hn' : n = (raw.takeWhile id).length := by simp [n,z,streamGateCount]
  have ht : n < raw.length := by simpa only [z,pairFst_pair] using hterm
  have hraw := terminatedUnary_reconstruction raw (by rw [← hn']; exact ht)
  rw [← hn'] at hraw
  have hplus : streamInit z = pair (raw.drop (n+1)) input := by
    simp [streamInit,z,n]
  rcases checkedOrbit_pair_or_empty z n with hempty | ⟨left,out,hout⟩
  · change 0 < (checkedGateMemo z).length at hmem
    rw [checkedGateMemo, ← show n = streamGateCount z from rfl, hempty] at hmem
    simp at hmem
  · change (pairFst (checkedGateMemo z)).length = 0 at hend
    have hb : checkedGateMemo z = pair left out := hout
    rw [hb,pairFst_pair] at hend
    have e : left = [] := List.length_eq_zero_iff.mp hend
    subst left
    rw [hplus] at hout
    obtain ⟨c,hc,hr,he⟩ := checkedOrbit_canonical hout
    have hco : raw = c.encode := by
      rw [hraw,hr,RawCircuit.encode,hc]
    have hcpos : 0 < c.length := by rw [hc]; exact hn
    have hnone : c.isEmpty = false := by
      cases c with
      | nil => simp at hcpos
      | cons g gs => rfl
    have hm : (streamMemoValues c input).toArray = out.toArray :=
      streamMemoValues_eq_of_success c input out.toArray he
    have hlen : out.length = input.length+c.length := by
      rw [← streamMemoValues_length c input]
      simpa using (congrArg Array.size hm).symm
    let j := input.length+c.length-1
    have hj : j < out.length := by dsimp [j]; omega
    let v := out[j]'hj
    have hval : c.eval? input = some v := by
      unfold RawCircuit.eval?
      rw [if_neg (by simp [hnone]),he]
      simp only [Bind.bind,Option.bind,List.getElem?_toArray]
      exact List.getElem?_eq_getElem hj
    have hv' : checkedCircuitInnerValid (pair raw input) := ⟨hn,hterm,hmem,by
      change (pairFst (checkedGateMemo z)).length = 0
      rw [hb,pairFst_pair]
      rfl⟩
    rw [checkedCircuitInnerResult,if_pos hv',hco,streamCircuitBit_of_eval c input v hval] at h
    exact ⟨c,hco,hval.trans (congrArg some (List.cons.inj h).1)⟩

#print axioms checkedInner_complete
#print axioms checkedInner_sound


def canonicalCircuitPair (z : List Bool) : Prop := z = pair (pairFst z) (pairSnd z)
instance (z : List Bool) : Decidable (canonicalCircuitPair z) := by
  unfold canonicalCircuitPair
  infer_instance

private theorem boolEqFP {a b : List Bool → Bool}
    (ha : FPPred (fun z => a z = true)) (hb : FPPred (fun z => b z = true)) :
    FPPred (fun z => a z = b z) := by
  apply ((ha.and hb).or (ha.not.and hb.not)).of_iff
  intro z
  cases a z <;> cases b z <;> decide

/-- Strict external pair guard. Re-encode the two projections, compare
physical lengths, and compare every physical bit by a bounded FP loop. -/
theorem canonicalCircuitPair_FP : FPPred canonicalCircuitPair := by
  let norm := fun z : List Bool => pair (pairFst z) (pairSnd z)
  have hn : norm ∈ FP := mem_FP_pair pairFst_mem_FP pairSnd_mem_FP
  have hl : FPPred (fun z => z.length = (norm z).length) :=
    FPPred.eq (UnaryFn.length id_mem_FP) (UnaryFn.length hn)
  have hp : FPPred (fun u => ((pairFst u)[(pairSnd u).length]?.getD false) =
      ((norm (pairFst u))[(pairSnd u).length]?.getD false)) :=
    boolEqFP (FPPred.getBit pairFst_mem_FP UnaryFn.index)
      (FPPred.getBit (mem_FP_comp pairFst_mem_FP hn) UnaryFn.index)
  apply (hl.and (hp.forall_lt (UnaryFn.length id_mem_FP))).of_iff
  intro z
  constructor
  · rintro ⟨hLen,h⟩
    apply List.ext_get hLen
    intro i hi hj
    have he := h i hi
    simp only [pairFst_pair,pairSnd_pair,List.length_replicate,
      List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at he
    exact he
  · intro he
    change z = norm z at he
    exact ⟨congrArg List.length he,fun i hi => by
      simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
      rw [← he]⟩

def strictCircuitResult (z : List Bool) : List Bool :=
  if canonicalCircuitPair z then checkedCircuitInnerResult z else []

theorem strictCircuitResult_mem_FP : strictCircuitResult ∈ FP :=
  canonicalCircuitPair_FP.ite_mem_FP checkedCircuitInnerResult_mem_FP (constFn_mem_FP [])

theorem strictCircuitResult_complete (c : RawCircuit) (x : List Bool) (b : Bool)
    (h : c.eval? x = some b) : strictCircuitResult (pair c.encode x) = [b] := by
  have hc : canonicalCircuitPair (pair c.encode x) := by simp [canonicalCircuitPair]
  rw [strictCircuitResult,if_pos hc]
  exact checkedInner_complete c x b h

/-- Full soundness for arbitrary external strings, including malformed
outer pairs, incomplete gates, trailing junk and bad references. -/
theorem strictCircuitResult_sound (z : List Bool) (b : Bool)
    (h : strictCircuitResult z = [b]) :
    ∃ c : RawCircuit, ∃ x : List Bool, z = pair c.encode x ∧ c.eval? x = some b := by
  have hc : canonicalCircuitPair z := by
    by_contra hf
    simp [strictCircuitResult,hf] at h
  have hp : z = pair (pairFst z) (pairSnd z) := hc
  rw [strictCircuitResult,if_pos hc] at h
  have hh : checkedCircuitInnerResult (pair (pairFst z) (pairSnd z)) = [b] := hp ▸ h
  obtain ⟨c,hr,he⟩ := checkedInner_sound _ _ b hh
  exact ⟨c,pairSnd z,hp.trans (congrArg (fun r => pair r (pairSnd z)) hr),he⟩

#print axioms strictCircuitResult_mem_FP
#print axioms strictCircuitResult_complete
#print axioms strictCircuitResult_sound

end PNPBlueprint.FixedAlternation.NativeSafety
