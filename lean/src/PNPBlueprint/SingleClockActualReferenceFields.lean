import Complexitylib.Models.TuringMachine.UTM.Internal.Desc
import Complexitylib.Classes.P.Unary
import Complexitylib.Classes.P

/-! 7960 pinned Lean 4.35.0-rc3; direct imports, lean --stdin exit 0, no sorryAx.
This produces the second argument of the raw forbid ABI once FP projections
of the literal deadline/header fields and paid trial width are supplied.
No extraction of those fields from the entire outer ABI is assumed proved. -/

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity

def leftPad (w : Nat) (bits : List Bool) : List Bool :=
  List.replicate (w-bits.length) false ++ bits

private theorem zeros_fromBits (k : Nat) (l : List Bool) :
    Nat.fromBits (List.replicate k false ++ l) = Nat.fromBits l := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ,Nat.fromBits] using ih

theorem leftPad_toBits {w : Nat} (bits : List Bool) (h : bits.length ≤ w) :
    leftPad w bits = Nat.toBits w (Nat.fromBits bits) := by
  apply Nat.fromBits_inj_of_length_eq
  · simp [leftPad,Nat.length_toBits]; omega
  · rw [leftPad,zeros_fromBits,Nat.fromBits_toBits
      ((Nat.fromBits_lt_pow_length bits).trans_le (Nat.pow_le_pow_right (by decide) h))]

theorem leftPad_mem_FP {W : List Bool → Nat} {f : List Bool → List Bool}
    (hW : UnaryFn W) (hf : f ∈ FP) :
    (fun z => leftPad (W z) (f z)) ∈ FP :=
  Cobham.appendFn_mem_FP ((hW.sub (UnaryFn.length hf)).replicate_mem_FP false) hf

def haltFieldBinary (start halt : List Bool) : List Bool :=
  if halt.length = start.length then halt else true :: List.replicate start.length false

theorem haltFieldBinary_mem_FP {f g : List Bool → List Bool}
    (hf : f ∈ FP) (hg : g ∈ FP)
    (he : FPPred (fun z => (g z).length = (f z).length)) :
    (fun z => haltFieldBinary (f z) (g z)) ∈ FP :=
  he.ite_mem_FP hg (mem_FP_comp (((UnaryFn.length hf).replicate_mem_FP false))
    (Cobham.cons_mem_FP true))

open TMDesc in
theorem haltFieldBinary_true_parse (start halt : List Bool) (tail : List Γw) :
    let description := (bitsToSyms start ++ Γw.blank :: (bitsToSyms halt ++ Γw.blank :: tail)).flatMap Γw.encode
    let raw := decodeDesc description
    (haltFieldBinary start halt).length ≤ raw.w+1 ∧
    Nat.fromBits (haltFieldBinary start halt) = min raw.qhalt (2^raw.w) := by
  dsimp only
  rw [decodeDesc, groupPairs_flatMap_encode]
  have hs (s : Γw) (hm : s ∈ bitsToSyms start) : s ≠ Γw.blank := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
    cases b <;> decide
  have hh (s : Γw) (hm : s ∈ bitsToSyms halt) : s ≠ Γw.blank := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
    cases b <;> decide
  have h1 := takeField_append hs (bitsToSyms halt ++ Γw.blank :: tail)
  have h2 := takeField_append hh tail
  let seq := bitsToSyms start ++ Γw.blank :: (bitsToSyms halt ++ Γw.blank :: tail)
  change (haltFieldBinary start halt).length ≤ (parseSyms seq).w+1 ∧
    Nat.fromBits (haltFieldBinary start halt) = min (parseSyms seq).qhalt (2^(parseSyms seq).w)
  have hw : (parseSyms seq).w = start.length := by
    unfold parseSyms seq
    rw [h1]
    dsimp only
    simp [bitsToSyms]
  have hv : (parseSyms seq).qhalt = (if halt.length = start.length then Nat.fromBits halt else 2^start.length) := by
    unfold parseSyms seq
    rw [h1]
    dsimp only
    rw [h2]
    simp only [fieldNat, filterMap_symBit?_bitsToSyms]
    simp [bitsToSyms]
  rw [hw,hv]
  by_cases h : halt.length = start.length
  · simpa [haltFieldBinary,h,Nat.min_eq_left
      ((Nat.fromBits_lt_pow_length halt).le.trans_eq (congrArg (fun n : Nat => 2^n) h))]
  · have hz := zeros_fromBits start.length []
    simp only [List.append_nil,Nat.fromBits] at hz
    simp [haltFieldBinary,h,Nat.fromBits,hz]

/-- Deadline uses the actual external binary word; halt is normalized directly
from the two real raw header fields. No unary numeric-value construction. -/
def clockRefFields (W : Nat) (deadline start halt : List Bool) : List Bool :=
  pair (leftPad W deadline) (leftPad W (haltFieldBinary start halt))

theorem clockRefFields_mem_FP {W : List Bool → Nat} {d f g : List Bool → List Bool}
    (hW : UnaryFn W) (hd : d ∈ FP) (hf : f ∈ FP) (hg : g ∈ FP)
    (he : FPPred (fun z => (g z).length = (f z).length)) :
    (fun z => clockRefFields (W z) (d z) (f z) (g z)) ∈ FP :=
  Cobham.pairFn_mem_FP (leftPad_mem_FP hW hd)
    (leftPad_mem_FP hW (haltFieldBinary_mem_FP hf hg he))

open TMDesc in
theorem clockRefFields_true_parse (W : Nat) (deadline start halt : List Bool) (tail : List Γw) :
    let description := (bitsToSyms start ++ Γw.blank :: (bitsToSyms halt ++ Γw.blank :: tail)).flatMap Γw.encode
    let raw := decodeDesc description
    deadline.length ≤ W → raw.w+1 ≤ W →
    clockRefFields W deadline start halt =
      pair (Nat.toBits W (Nat.fromBits deadline)) (Nat.toBits W (min raw.qhalt (2^raw.w))) := by
  dsimp only
  intro hd hw
  obtain ⟨hl,hv⟩ := haltFieldBinary_true_parse start halt tail
  unfold clockRefFields
  rw [leftPad_toBits deadline hd,leftPad_toBits _ (hl.trans hw),hv]

#print axioms clockRefFields_mem_FP
#print axioms clockRefFields_true_parse
#print axioms leftPad_mem_FP
#print axioms haltFieldBinary_true_parse
end PNPBlueprint.FixedAlternation.NativeSafety